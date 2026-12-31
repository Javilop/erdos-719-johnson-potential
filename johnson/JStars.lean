import JRows

open Finset
namespace Johnson

variable {F : Family} {B U V X : Row}

def nb (F : Family) (B : Row) : Family := F.filter (edge B)
def live (F : Family) (X : Row) : Family := F.filter fun B => ¬close B X
def lost (F : Family) (B X : Row) : Family := (nb F B).filter fun U => close U X
def branch (Y : Family) (B : Row) (i : ℕ) := Y.filter fun U => key B U = i
def degree (F : Family) (B : Row) (i : ℕ) : ℕ := (branch (nb F B) B i).card
def twins (F : Family) (B U : Row) :=
  (nb F B).filter fun V => U ≠ V ∧ key U B = key V B
def turns (F : Family) (B U : Row) := (nb F U).filter fun X => ¬close B X

@[simp] lemma mem_nb : U ∈ nb F B ↔ U ∈ F ∧ edge B U := mem_filter
@[simp] lemma mem_live : B ∈ live F X ↔ B ∈ F ∧ ¬close B X := mem_filter
@[simp] lemma mem_lost : U ∈ lost F B X ↔ U ∈ nb F B ∧ close U X := mem_filter
@[simp] lemma mem_turns : X ∈ turns F B U ↔ X ∈ nb F U ∧ ¬close B X := mem_filter
@[simp] lemma mem_branch {i} : U ∈ branch F B i ↔ U ∈ F ∧ key B U = i := mem_filter
@[simp] lemma mem_twins :
    V ∈ twins F B U ↔ V ∈ nb F B ∧ U ≠ V ∧ key U B = key V B := mem_filter

lemma twins.swap (h : V ∈ twins F B U) (hu : U ∈ nb F B) : U ∈ twins F B V := by
  obtain ⟨_, ne, k⟩ := mem_twins.mp h
  exact mem_twins.mpr ⟨hu, ne.symm, k.symm⟩

lemma twins.tri (h : V ∈ twins F B U) (e : edge B U) :
    edge U V ∧ key U V = key B V ∧ key V U = key B U ∧ key B U ≠ key B V := by
  obtain ⟨hv, ne, k⟩ := mem_twins.mp h
  have f := (mem_nb.mp hv).2
  obtain ⟨a, b, c⟩ := e.sameAdd f ne k
  exact ⟨a, b, c, fun hi => ne (e.unique f hi k)⟩

lemma twins.rev (h : V ∈ twins F B U) (e : edge B U) : V ∈ twins F U B := by
  obtain ⟨hv, _, _⟩ := mem_twins.mp h
  obtain ⟨f, _, k, _⟩ := twins.tri h e
  exact mem_twins.mpr ⟨mem_nb.mpr ⟨(mem_nb.mp hv).1, f⟩, (mem_nb.mp hv).2.ne, k.symm⟩

theorem twins_symm (e : edge B U) : twins F B U = twins F U B := by
  ext V
  exact ⟨fun h => twins.rev h e, fun h => twins.rev h e.rev⟩

/-- The two steps of a non-closing walk involve two distinct removed points
    and two distinct added points. -/
theorem apart (e : edge B U) (g : edge U X) (s : ¬close B X) :
    key B U ≠ key U X ∧ key U B ≠ key X U ∧
    B \ X = {key B U, key U X} ∧ X \ B = {key U B, key X U} := by
  have t := mt (triangle e.rev g).mpr s
  have a := e.out
  have b := e.rev.out
  have c := g.out
  have d := g.rev.out
  unfold away at a b c d
  refine ⟨fun h => a.2.1 (h.symm ▸ c.1), fun h => d.2.1 (h ▸ b.1), ?_, ?_⟩
  all_goals
    ext z
    simp only [mem_sdiff, mem_insert, mem_singleton]
    by_cases hz : z ∈ U <;> grind

lemma losses (s : ¬close B X) (hu : U ∈ lost F B X) :
    key B U ∈ B \ X ∧ key U B ∈ X \ B ∧ (B \ X).card = 2 ∧ (X \ B).card = 2 := by
  obtain ⟨n, c⟩ := mem_lost.mp hu
  have e := (mem_nb.mp n).2
  have g : edge U X := c.resolve_left (by rintro rfl; exact s (Or.inr e))
  obtain ⟨h, k, a, b⟩ := apart e g s
  simp [a, b, h, k]

end Johnson
