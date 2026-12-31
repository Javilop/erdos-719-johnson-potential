import JTransfer

open Finset
namespace Johnson

variable {F : Family} {B U V X : Row} {T : Table}

namespace Table
variable (T : Table)

lemma charge_pair (F : Family) (B : Row) (i j : ℕ) :
    -((min (degree F B i) (degree F B j) : ℕ) * T.charge B (degree F B) i j) ≤
      (common (nb F B) B i j : ℤ) * T.net B (degree F B) i j +
      (common (nb F B) B j i : ℤ) * T.net B (degree F B) j i := by
  by_cases ne : i = j
  · subst j
    simp [charge, common_zero (nb_edge F B)]
  have lc : (common (nb F B) B i j : ℤ) ≤
      ((min (degree F B i) (degree F B j) : ℕ) : ℤ) :=
    Int.ofNat_le.mpr (common_le (nb_edge F B) i j)
  rw [common_symm (nb F B) B j i, ← mul_add]
  have low : 0 ≤ T.charge B (degree F B) i j := by simp [charge, ne]
  have cap : -(T.net B (degree F B) i j + T.net B (degree F B) j i) ≤
      T.charge B (degree F B) i j := by simp [charge, ne]
  have v := mul_le_mul_of_nonneg_right lc low
  have w := mul_le_mul_of_nonneg_left cap (Int.natCast_nonneg (common (nb F B) B i j))
  rw [mul_neg] at w
  omega

lemma charges (F : Family) (B : Row) :
    -(∑ i ∈ B, ∑ j ∈ B, (min (degree F B i) (degree F B j) : ℕ) *
        T.charge B (degree F B) i j) ≤
      2 * overlap (nb F B) B (T.net B (degree F B)) := by
  rw [overlap_eq (nb_edge F B), two_mul]
  have h := sum_le_sum (s := B) (fun i _ =>
    sum_le_sum (s := B) (fun j _ => T.charge_pair F B i j))
  simp only [sum_neg_distrib, sum_add_distrib] at h
  rw [sum_comm (f := fun i j =>
    (common (nb F B) B j i : ℤ) * T.net B (degree F B) j i)] at h
  exact h

lemma money (F : Family) (B : Row) :
    (∑ U ∈ nb F B, (T.income F B U - T.cost F B U)) =
    (∑ i ∈ B, (degree F B i : ℤ) * T.base B (degree F B) i) +
      overlap (nb F B) B (T.net B (degree F B)) := by
  rw [show (∑ i ∈ B, (degree F B i : ℤ) * T.base B (degree F B) i) =
      ∑ U ∈ nb F B, T.base B (degree F B) (key B U) from
        (split_value (nb_edge F B) _).symm]
  unfold overlap
  rw [← sum_add_distrib]
  refine sum_congr rfl fun U _ => ?_
  unfold income cost base net
  rw [size_nb, sum_sub_distrib]
  change (_ + _ - (_ + _)) = _ + ((∑ V ∈ twins F B U,
    T.outlay B (degree F B) (key B U) (key B V)) -
    (∑ V ∈ twins F B U, T.keep B (degree F B) (key B U) (key B V)))
  ring

theorem row_budget (ok : T.OK B (degree F B)) :
    (1 + ((nb F B).card : ℤ)) * T.value F B ≤
      T.K + ∑ U ∈ nb F B, (T.income F B U - T.cost F B U) := by
  rw [T.money]
  have h := ok.transfer
  rw [size_nb] at h
  unfold value
  linarith only [h, T.charges F B]

end Table
end Johnson
