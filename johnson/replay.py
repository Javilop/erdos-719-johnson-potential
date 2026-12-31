"""Replay the Johnson packing argument for Erdős #719."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
from tempfile import TemporaryDirectory
import time
ROOT = Path(__file__).resolve().parent
PINS = dict(line.split() for line in (ROOT / "revisions.txt").read_text().splitlines())
FLAGS = ["lean", "-j1", "-s65520", "-E", "hasSorry", "-DwarningAsError=true", "-Dformat.width=1000000"]

def require(flag, why):
    if not flag:
        raise RuntimeError(why)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def retry(fn):
    for num in range(3):
        try:
            return fn()
        except (OSError, sp.CalledProcessError):
            if num == 2:
                raise
            time.sleep(3 * (num + 1))

def run(wd,*args):
    return sp.check_output(args,cwd=wd,text=True,stderr=sp.STDOUT).strip()

def checkout(dst, url, sha):
    require(re.fullmatch(r"https://github\.com/[\w.-]+/[\w.-]+/?",url) and
            re.fullmatch(r"[a-f0-9]{40}",sha), "Dependency URL or revision")
    dst.mkdir(parents=True)
    run(dst,"git","init","-q")
    run(dst,"git","remote","add","origin",url)
    retry(lambda:sp.run(["git","fetch","--depth=1","--no-tags","origin",sha],cwd=dst,check=True))
    run(dst,"git","checkout","-q","--detach",sha)
    require(run(dst,"git","rev-parse","HEAD") == sha,"Bad dependency revision")
    print("Pinned", dst.name, sha)

def libraries(work,modules,local):
    require(len(PINS) == 8 and PINS["mathlib"] == "fc4f59e577feb1a4956671bc04ac18aaaf8cd842", "Unexpected pins")
    if local:
        libs = Path(local).resolve()
        require((libs / "revisions.txt").read_bytes() == (ROOT / "revisions.txt").read_bytes(),"Cache revision list")
        require((libs / "complete").is_file() and all((libs / name).is_dir() for name in PINS), "Incomplete cache")
        print("Using existing Mathlib cache at pinned revisions")
        return [libs / name for name in PINS]
    mathlib = work / "mathlib"
    checkout(mathlib,"https://github.com/leanprover-community/mathlib4",PINS["mathlib"])
    require((mathlib/"lean-toolchain").read_text().strip() == (ROOT/"lean-toolchain").read_text().strip(),"Lean version")
    manifest_bytes = (mathlib/"lake-manifest.json").read_bytes()
    require(digest(manifest_bytes) == "11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5",
            "Mathlib manifest digest")
    packages = json.loads(manifest_bytes)["packages"]
    expected = {n:r for n,r in PINS.items() if n!="mathlib"}
    # Cli is used by Lake tooling. The local proof does not import it.
    expected["Cli"] = "50810f72af7618bee62fe9800dc26e806c188703"
    require({x["name"]:x["rev"] for x in packages} == expected,"Unexpected dependency")
    dirs = [mathlib]
    for x in packages:
        dest = mathlib/".lake/packages"/x["name"]
        checkout(dest,x["url"],x["rev"])
        dirs.append(dest)
    os.environ["MATHLIB_CACHE_DIR"] = str(work/"cache")
    retry(lambda:sp.run(["lake","exe","cache","get",*modules],cwd=mathlib,check=True))
    for root in dirs:
        rev = PINS["mathlib"] if root == mathlib else expected[root.name]
        require(run(root,"git","rev-parse","HEAD") == rev,"Dependency revision changed")
        require(not run(root,"git","status","--porcelain","--untracked-files=no"),"Dependency changed")
    return [p / ".lake/build/lib/lean" for p in dirs]


MODULES = "JRows JStars JCounts JOverlap JProfiles JLoss JGain JTravel JTransfer JBudget JAverage JPacking JAudit".split()
NAMES = "edge.unique triangle twins_symm apart losses face_degree remove_partition twin_turns twin_count common_le common_zero overlap_eq size_nb degree_after loss_cap profile_after two_sums Table.gain_le Table.total_gain Table.credit_eq Table.bridge Table.credit_bound Table.charges Table.row_budget Table.income_swap Table.average Table.pack degree_bound edge_of_face johnson".split()
EDITS = [
    ('JStars', '(X \\ B).card = 2 :=', '(X \\ B).card = 1 :='),
    ('JCounts', '+ 1 = degree F U (key B V)', '+ 2 = degree F U (key B V)'),
    ('JOverlap', 'common Y B i i = 0', 'common Y B i i = 1'),
    ('JLoss', '≤ min 2 (degree F B i) :=', '≤ min 1 (degree F B i) :='),
    ('JGain', 'T.gain F B X ≤ T.value', 'T.gain F B X + 1 ≤ T.value'),
    ('JTravel', '((degree F U (key B V) : ℤ) - 1)', '((degree F U (key B V) : ℤ) + 1)'),
    ('JTransfer', '- (A-g)*(d-1) ≤', '+ (A-g)*(d-1) ≤'),
    ('JBudget', 'T.K + ∑ U ∈ nb F B', 'T.K - 1 + ∑ U ∈ nb F B'),
    ('JAverage', '≤ ∑ _X ∈ F, T.K', '≤ ∑ _X ∈ F, T.K - 1'),
    ('JPacking', 'R.card + 1 ≠ k', 'R.card + 2 ≠ k'),
    ('JPacking', 'T.W B (degree F B)) ≤ T.K * P.card', 'T.W B (degree F B)) + 1 ≤ T.K * P.card'),
]


def check(wd, deps):
    wd.mkdir()
    os.environ["LEAN_PATH"] = os.pathsep.join(map(str, [wd, *deps]))
    for mod in MODULES:
        src = mod + ".lean"
        shutil.copyfile(ROOT/src, wd/src)
        p = sp.run([*FLAGS, "-o", mod+".olean", src], cwd=wd,
                   stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
        if p.stdout:
            print(p.stdout.strip())
        require(p.returncode == 0, "Compilation " + mod)
        print("PASS", mod)
    expected = []
    for name in NAMES:
        axioms = "propext, Classical.choice, Quot.sound"
        expected.append(f"'Johnson.{name}' depends on axioms: [{axioms}]")
    require(p.stdout.strip().splitlines() == expected, "Axiom audit")
    sp.run(["leanchecker", "--fresh", "-v", "JAudit"], cwd=wd, check=True)
    print("PASS fresh replay and", len(expected), "axiom reports")
    for mod, old, new in EDITS:
        code = (ROOT/(mod+".lean")).read_text()
        require(code.count(old) == 1, "Mutation selector " + old)
        (wd/"Changed.lean").write_text(code.replace(old, new))
        p = sp.run([*FLAGS, "Changed.lean"], cwd=wd, text=True,
                   stdout=sp.PIPE, stderr=sp.STDOUT)
        require(p.returncode == 1 and "Changed.lean:" in p.stdout and
                "error" in p.stdout and "unknown module" not in p.stdout,
                "Negative control " + old + "\n" + p.stdout[:500])
        print("Rejected", mod, old, "=>", new)
    print("PASS", len(EDITS), "negative controls")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--local", help="optional pre-pinned library cache")
    args = parser.parse_args()
    require("611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in run(ROOT, "lean", "--version"),
            "Wrong Lean")
    imports = set()
    for mod in MODULES:
        src = (ROOT/(mod+".lean")).read_text()
        require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|run_tac|set_option|implemented_by)\b", src), "Unapproved token " + mod)
        for name in re.findall(r"^import (\S+)", src, re.M):
            if name.startswith("Mathlib."):
                imports.add(name)
            else:
                require(name in MODULES[:MODULES.index(mod)], "Unexpected import " + name)
    os.environ["LEAN_NUM_THREADS"] = "1"
    with TemporaryDirectory() as td:
        tmp = Path(td)
        check(tmp/"proof", libraries(tmp, sorted(imports), args.local))


if __name__ == "__main__":
    main()
