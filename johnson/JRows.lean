import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Max

open Finset
namespace Johnson

abbrev Row := Finset ℕ
abbrev Family := Finset Row

variable {B U V X : Row}

def edge (B U : Row) : Prop := (B \ U).card = 1 ∧ (U \ B).card = 1

instance (B U : Row) : Decidable (edge B U) := by unfold edge; infer_instance

def close (B U : Row) : Prop := U = B ∨ edge B U

instance (B U : Row) : Decidable (close B U) := by unfold close; infer_instance

def key (B U : Row) : ℕ := if h : (B \ U).Nonempty then (B \ U).min' h else 0

def away (B U : Row) (i : ℕ) : Prop :=
  i ∈ B ∧ i ∉ U ∧ ∀ x ∈ B, x ∉ U → x = i

lemma away_iff {i : ℕ} : away B U i ↔ B \ U = {i} := by
  constructor
  · intro h
    unfold away at h
    ext z
    simp only [mem_sdiff, mem_singleton]
    grind
  · intro h
    have test (z : ℕ) : z ∈ B ∧ z ∉ U ↔ z = i := by
      rw [← mem_sdiff, h, mem_singleton]
    exact ⟨((test i).mpr rfl).1, ((test i).mpr rfl).2,
      fun z hz hu => (test z).mp ⟨hz, hu⟩⟩

lemma away.key_eq {i : ℕ} (a : away B U i) : key B U = i := by
  unfold key
  simp [away_iff.mp a]

lemma edge.rev (e : edge B U) : edge U B := e.symm
lemma close.rev (e : close B U) : close U B := e.imp Eq.symm edge.rev

lemma edge.ne (e : edge B U) : B ≠ U := by
  rintro rfl
  simp [edge] at e

lemma edge.out (e : edge B U) : away B U (key B U) := by
  obtain ⟨i, h⟩ := card_eq_one.mp e.1
  have a := away_iff.mpr h
  rw [a.key_eq]
  exact a

lemma edge.make {i j : ℕ} (h : away B U i) (g : away U B j) : edge B U := by
  simp [edge, away_iff.mp h, away_iff.mp g]

lemma edge.unique (e : edge B U) (f : edge B V)
    (hi : key B U = key B V) (hx : key U B = key V B) : U = V := by
  have a := e.out
  have b := f.out
  have c := e.rev.out
  have d := f.rev.out
  unfold away at a b c d
  ext z
  by_cases hz : z ∈ B <;> grind

lemma edge.sameAdd (e : edge B U) (f : edge B V) (hne : U ≠ V)
    (hx : key U B = key V B) :
    edge U V ∧ key U V = key B V ∧ key V U = key B U := by
  have hi : key B U ≠ key B V := fun h => hne (e.unique f h hx)
  have a := e.out
  have b := f.out
  have c := e.rev.out
  have d := f.rev.out
  unfold away at a b c d
  have g : away U V (key B V) := by unfold away; grind
  have r : away V U (key B U) := by unfold away; grind
  exact ⟨edge.make g r, g.key_eq, r.key_eq⟩

lemma edge.sameDrop (e : edge B U) (f : edge B V) (hne : U ≠ V)
    (hi : key B U = key B V) : edge U V := by
  have hx : key U B ≠ key V B := fun h => hne (e.unique f hi h)
  have a := e.out
  have b := f.out
  have c := e.rev.out
  have d := f.rev.out
  unfold away at a b c d
  have g : away U V (key U B) := by unfold away; grind
  have r : away V U (key V B) := by unfold away; grind
  exact edge.make g r

theorem triangle (e : edge B U) (f : edge B V) :
    close U V ↔ key B U = key B V ∨ key U B = key V B := by
  by_cases h : U = V
  · subst V
    simp [close]
  constructor
  · intro g
    have a := e.out
    have b := f.out
    have c := e.rev.out
    have d := f.rev.out
    have z := (g.resolve_left (Ne.symm h)).out
    unfold away at a b c d z
    grind
  · rintro (hi|hx)
    · exact Or.inr (e.sameDrop f h hi)
    · exact Or.inr (e.sameAdd f h hx).1

end Johnson
