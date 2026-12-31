import JOverlap

open Finset
namespace Johnson

variable {F : Family} {B U V X : Row}

variable {Y : Family}

abbrev Vec := ℕ → ℕ
abbrev Price := Row → Vec → ℕ → ℤ

/-- All values except counts and the degree cap use the same integer scale. -/
structure Table where
  K : ℤ
  s : ℕ
  W : Row → Vec → ℤ
  A : ℕ → ℤ
  P : ℕ → ℕ → ℤ
  h : Price
  gamma : Row → Vec → ℕ → ℕ → ℤ
  star : Price

def size (B : Row) (d : Vec) : ℕ := ∑ i ∈ B, d i
def lower (d : Vec) (i j a b : ℕ) : Vec :=
  fun l => d l - (if l = i then a else 0) - (if l = j then b else 0)

namespace Table
variable (T : Table)

def base (B : Row) (d : Vec) (i : ℕ) :=
  T.P (d i) (size B d - d i) - T.star B d i

def keep (B : Row) (d : Vec) (i j : ℕ) :=
  (T.A (d i) - T.gamma B d i j) * ((d i : ℤ) - 1) + T.h B d i

def outlay (_B : Row) (d : Vec) (i j : ℕ) :=
  T.A (d i) * ((min (d i) (d j) : ℕ) - (1:ℤ))

/-- Equals Z_ij - h_i in §2. -/
def net (B : Row) (d : Vec) (i j : ℕ) := T.outlay B d i j - T.keep B d i j

def charge (B : Row) (d : Vec) (i j : ℕ) :=
  if i = j then (0 : ℤ) else max 0 (-(T.net B d i j + T.net B d j i))

/-- Local tests at a single labelled profile. The last line doubles the
    transfer inequality and sums the correction over ordered pairs. -/
structure OK (B : Row) (d : Vec) : Prop where
  cap : ∀ i ∈ B, d i ≤ T.s
  gamma_ok : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → 0 < d i → 0 < d j →
    0 ≤ T.gamma B d i j ∧ T.gamma B d i j ≤ T.A (d i)
  dual : ∀ i ∈ B, 0 < d i → ∀ y ≤ (B.card-1)*T.s,
    T.P (d i) y - T.star B d i ≤ T.h B d i * y
  drop : ∀ i ∈ B, ∀ j ∈ B, i ≠ j →
    ∀ a ≤ min 2 (d i), ∀ b ≤ min 2 (d j),
    ((a:ℤ) * T.h B d i + (b:ℤ) * T.h B d j) +
      (min a b : ℕ) * (T.gamma B d i j + T.gamma B d j i) ≤
      T.W B (lower d i j a b) - T.W B d
  transfer : 2 * ((1 + (size B d : ℤ)) * T.W B d) ≤
    2 * (T.K + ∑ i ∈ B, (d i : ℤ) * T.base B d i) -
      ∑ i ∈ B, ∑ j ∈ B, (min (d i) (d j) : ℕ) * T.charge B d i j

/-- Test the finite box on each row. Values outside B are zero. -/
def passes (F : Family) : Prop :=
  ∀ B ∈ F, ∀ d : Vec, (∀ i, d i ≤ degree F B i) → T.OK B d

def value (F : Family) (B : Row) : ℤ := T.W B (degree F B)
def phi (F : Family) := ∑ B ∈ F, T.value F B
end Table

lemma nb_edge (F : Family) (B : Row) : ∀ U ∈ nb F B, edge B U :=
  fun _ hu => (mem_nb.mp hu).2

lemma size_nb (F : Family) (B : Row) : size B (degree F B) = (nb F B).card := by
  have t := split_sum (nb_edge F B) (fun _ => (1:ℕ))
  simpa [size, degree] using t.symm

lemma key_pos (hu : U ∈ nb F B) : 0 < degree F B (key B U) :=
  card_pos.mpr ⟨U, mem_branch.mpr ⟨hu, rfl⟩⟩

lemma degree_mono (h : F ⊆ Y) (B : Row) (i : ℕ) : degree F B i ≤ degree Y B i := by
  apply card_le_card
  intro U hu
  simp only [mem_branch, mem_nb] at hu ⊢
  exact ⟨⟨h hu.1.1, hu.1.2⟩, hu.2⟩

variable {T : Table}

lemma Table.passes.mono (h : T.passes F) (hy : Y ⊆ F) : T.passes Y :=
  fun B hb d hd => h B (hy hb) d (fun i => (hd i).trans (degree_mono hy B i))

lemma Table.passes.here (h : T.passes F) (hb : B ∈ F) : T.OK B (degree F B) :=
  h B hb _ (fun _ => le_rfl)

end Johnson
