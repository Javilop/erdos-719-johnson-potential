import JLoss

open Finset
namespace Johnson

variable {F : Family} {B U V X : Row} {T : Table}

namespace Table

def gain (T : Table) (F : Family) (B X : Row) : ℤ :=
  (∑ U ∈ lost F B X, T.h B (degree F B) (key B U)) +
    overlap (lost F B X) B (T.gamma B (degree F B))

theorem gain_le (ok : T.OK B (degree F B)) (s : ¬close B X) :
    T.gain F B X ≤ T.value (live F X) B - T.value F B := by
  rcases (lost F B X).eq_empty_or_nonempty with h | ⟨U, hu⟩
  · have eq : degree (live F X) B = degree F B := by
      funext i
      simpa [h, branch] using degree_after F B X i
    simp [gain, h, value, eq, overlap]
  obtain ⟨i, j, ne, e⟩ := card_eq_two.mp (losses s hu).2.2.1
  have ij : ({i,j} : Row) ⊆ B := e ▸ sdiff_subset
  have hi : i ∈ B := ij (by simp)
  have hj : j ∈ B := ij (by simp)
  have cut := ok.drop i hi j hj ne _ (loss_cap s F i) _ (loss_cap s F j)
  unfold gain value
  rw [two_sums (loss_edge F B X) ij ne (loss_support s e F), profile_after s e ne]
  refine le_trans ?_ cut
  apply add_le_add_right
  have hc := common_le (loss_edge F B X) i j
  rcases Nat.eq_zero_or_pos (degree F B i) with h|h
  · have c := loss_cap s F i
    have z : (branch (lost F B X) B i).card = 0 := by omega
    have zz : common (lost F B X) B i j = 0 := by omega
    simp [z, zz]
  rcases Nat.eq_zero_or_pos (degree F B j) with k|k
  · have c := loss_cap s F j
    have z : (branch (lost F B X) B j).card = 0 := by omega
    have zz : common (lost F B X) B i j = 0 := by omega
    simp [z, zz]
  exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hc)
    (add_nonneg (ok.gamma_ok i hi j hj ne h k).1 (ok.gamma_ok j hj i hi ne.symm k h).1)

end Table
end Johnson
