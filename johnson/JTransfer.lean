import JTravel

open Finset
namespace Johnson

variable {F : Family} {B U V X : Row} {T : Table}

namespace Table

lemma dual_range (ok : T.OK U (degree F U)) (e : edge B U) :
    (nb F U).card - degree F U (key U B) ≤ (U.card-1)*T.s := by
  have h := e.rev.out.1
  have l := sum_le_card_nsmul (U.erase (key U B)) (degree F U) T.s
    (fun x hx => ok.cap x (mem_of_mem_erase hx))
  rw [card_erase_of_mem h, nsmul_eq_mul] at l
  rw [← size_nb, size, ← add_sum_erase _ _ h, Nat.add_sub_cancel_left]
  exact l

lemma bridge_arith {A g y d : ℤ} (hg : 0 ≤ g) (ha : g ≤ A) :
    A * (min d y - 1) - (A-g)*(d-1) ≤ (y-1)*g := by
  rcases le_total d y with h|h
  · rw [min_eq_left h]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hg]
  · rw [min_eq_right h]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h)]

lemma bridge (ok : T.OK B (degree F B)) (hu : U ∈ nb F B) (hv : V ∈ twins F B U)
    (hb : B ∈ F) :
    T.outlay U (degree F U) (key U B) (key U V) - T.keep B (degree F B) (key B U) (key B V) ≤
    ((degree F U (key B V) : ℤ) - 1) * T.gamma B (degree F B) (key B U) (key B V) -
      T.h B (degree F B) (key B U) := by
  obtain ⟨u, e⟩ := mem_nb.mp hu
  obtain ⟨_, hj, _, ne⟩ := twins.tri hv e
  have v := (mem_twins.mp hv).1
  have h := ok.gamma_ok _ e.out.1 _ (mem_nb.mp v).2.out.1 ne (key_pos hu) (key_pos v)
  unfold outlay keep
  rw [← face_degree hb u e, hj, Nat.cast_min, ← sub_sub]
  have w := bridge_arith (d := (degree F B (key B U) : ℤ)) (y := (degree F U (key B V) : ℤ)) h.1 h.2
  omega

theorem credit_bound (hb : B ∈ F) (hu : U ∈ nb F B) (h : T.passes F) :
    T.income F U B - T.cost F B U ≤ T.credit F B U := by
  obtain ⟨u, e⟩ := mem_nb.mp hu
  have d := face_degree hb u e
  have dx := key_pos hu
  have same : B.card = U.card := by
    have q := card_sdiff_add_card_inter B U
    have r := card_sdiff_add_card_inter U B
    rw [inter_comm U B] at r
    rw [e.1] at q
    rw [e.2] at r
    omega
  have ran := dual_range (h.here u) e
  rw [← same] at ran
  have dual := (h.here hb).dual _ e.out.1 dx _ ran
  rw [← d] at dual
  have cnt := remove_partition (F := F) e
  have exactCount : (((nb F U).card - degree F B (key B U) : ℕ) : ℤ) =
      (twins F B U).card + ((turns F B U).card : ℤ) := by omega
  rw [exactCount] at dual
  have bb := sum_le_sum (fun V hv => bridge (h.here hb) hu hv hb)
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul] at bb
  unfold income cost
  rw [twins_symm e.rev, T.credit_eq e, ← d]
  linarith only [bb, dual]

end Table
end Johnson
