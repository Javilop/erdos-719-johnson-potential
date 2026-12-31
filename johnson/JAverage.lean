import JBudget

open Finset
namespace Johnson

variable {F : Family} {B U V X : Row} {T : Table}

namespace Table

def change (T : Table) (F : Family) (B X : Row) :=
  T.value F B - (if close B X then 0 else T.value (live F X) B)

lemma change_col (T : Table) (F : Family) (X : Row) :
    ∑ B ∈ F, T.change F B X = T.phi F - T.phi (live F X) := by
  unfold phi change live
  rw [sum_sub_distrib, sum_filter]
  simp only [ite_not]

lemma change_row (hb : B ∈ F) (ok : T.OK B (degree F B)) :
    ∑ X ∈ F, T.change F B X ≤
      (1 + ((nb F B).card : ℤ)) * T.value F B - ∑ U ∈ nb F B, T.credit F B U := by
  have b (X : Row) : T.change F B X ≤
      (if close B X then T.value F B else 0) - (if close B X then 0 else T.gain F B X) := by
    by_cases h : close B X
    · simp [change, h]
    · simp only [change, h, ↓reduceIte]
      have := gain_le ok h
      omega
  have hx : {X ∈ F | close B X} = insert B (nb F B) := by
    ext X
    rw [mem_filter, mem_insert, mem_nb]
    unfold close
    grind
  have hn : B ∉ nb F B := fun h => (mem_nb.mp h).2.ne rfl
  have lower := sum_le_sum (s := F) (fun X _ => b X)
  rw [sum_sub_distrib, T.total_gain, ← sum_filter, hx, sum_const, nsmul_eq_mul,
    card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one, add_comm _ (1:ℤ)] at lower
  exact lower

lemma change_sum (hb : B ∈ F) (h : T.passes F) :
    ∑ X ∈ F, T.change F B X ≤ T.K + (∑ U ∈ nb F B, T.income F B U) -
      ∑ U ∈ nb F B, T.income F U B := by
  have row := T.row_budget (h.here hb)
  have pay := sum_le_sum (s := nb F B) (fun _ hu => credit_bound hb hu h)
  rw [sum_sub_distrib] at row pay
  linarith only [row, pay, change_row hb (h.here hb)]

lemma income_swap (T : Table) (F : Family) :
    ∑ B ∈ F, ∑ U ∈ nb F B, T.income F B U =
    ∑ B ∈ F, ∑ U ∈ nb F B, T.income F U B := by
  unfold nb
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun U _ => sum_congr rfl fun B _ => ?_
  have eq : edge B U ↔ edge U B := ⟨edge.rev, edge.rev⟩
  simp only [eq]

theorem average (h : T.passes F) :
    (∑ X ∈ F, (T.phi F - T.phi (live F X))) ≤ ∑ _X ∈ F, T.K := by
  have bound := sum_le_sum (s := F) (fun _ hb => change_sum hb h)
  rw [sum_sub_distrib, sum_add_distrib, T.income_swap, add_sub_cancel_right,
    sum_comm] at bound
  simp only [change_col] at bound
  exact bound

end Table
end Johnson
