import JGain

open Finset
namespace Johnson

variable {F : Family} {B U V X : Row} {T : Table}

namespace Table
variable (T : Table)
def walk (F : Family) (B U X : Row) : ℤ :=
  T.h B (degree F B) (key B U) +
  ∑ V ∈ twins F B U with close V X, T.gamma B (degree F B) (key B U) (key B V)
def credit (F : Family) (B U : Row) := ∑ X ∈ turns F B U, T.walk F B U X
def income (F : Family) (B U : Row) :=
  T.P (degree F B (key B U)) ((nb F B).card - degree F B (key B U)) +
  ∑ V ∈ twins F B U, T.outlay B (degree F B) (key B U) (key B V)
def cost (F : Family) (B U : Row) :=
  T.star B (degree F B) (key B U) +
  ∑ V ∈ twins F B U, T.keep B (degree F B) (key B U) (key B V)

lemma gain_eq (F : Family) (B X : Row) :
    T.gain F B X = ∑ U ∈ lost F B X, T.walk F B U X := by
  unfold gain overlap walk
  rw [sum_add_distrib]
  congr 1
  refine sum_congr rfl fun U _ => ?_
  have eq : {V ∈ lost F B X | related B U V} = {V ∈ twins F B U | close V X} := by
    ext V
    rw [mem_filter, mem_filter, mem_lost, mem_twins]
    unfold related
    grind
  rw [eq]

theorem total_gain (F : Family) (B : Row) :
    ∑ X ∈ F, (if close B X then 0 else T.gain F B X) =
    ∑ U ∈ nb F B, T.credit F B U := by
  have slice (X : Row) : (if close B X then 0 else T.gain F B X) =
      ∑ U ∈ nb F B, if close U X ∧ ¬close B X then T.walk F B U X else 0 := by
    by_cases h : close B X
    · simp [h]
    · simp [h, T.gain_eq, lost, sum_filter]
  simp only [slice, credit]
  rw [sum_comm]
  refine sum_congr rfl fun U hu => ?_
  rw [← sum_filter]
  have e := (mem_nb.mp hu).2
  have eq : {X ∈ F | close U X ∧ ¬close B X} = turns F B U := by
    ext X
    rw [mem_filter, mem_turns, mem_nb]
    unfold close
    grind
  rw [eq]

lemma credit_eq (e : edge B U) :
    T.credit F B U = ((turns F B U).card : ℤ) * T.h B (degree F B) (key B U) +
      ∑ V ∈ twins F B U, ((degree F U (key B V) : ℤ) - 1) *
        T.gamma B (degree F B) (key B U) (key B V) := by
  unfold credit walk
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  congr 1
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun V hv => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hc := twin_count e hv
  rw [← hc]
  simp

end Table
end Johnson
