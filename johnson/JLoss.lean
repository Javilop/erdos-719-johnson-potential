import JProfiles

open Finset
namespace Johnson

variable {F : Family} {B U V X : Row} {Y : Family} {i j : ℕ}

lemma loss_edge (F : Family) (B X : Row) : ∀ U ∈ lost F B X, edge B U :=
  fun _ hu => (mem_nb.mp (mem_lost.mp hu).1).2

lemma degree_after (F : Family) (B X : Row) (i : ℕ) :
    degree (live F X) B i + (branch (lost F B X) B i).card = degree F B i := by
  let L := branch (nb F B) B i
  have p : branch (nb (live F X) B) B i = L.filter (fun U => ¬close U X) := by
    ext U
    simp only [L, mem_filter, mem_nb, mem_live, mem_branch]
    grind
  have q : branch (lost F B X) B i = L.filter (fun U => close U X) := by
    ext U
    simp only [L, mem_filter, mem_lost, mem_branch]
    grind
  unfold degree
  rw [p, q, add_comm]
  exact card_filter_add_card_filter_not _

lemma loss_cap (s : ¬close B X) (F : Family) (i : ℕ) :
    (branch (lost F B X) B i).card ≤ min 2 (degree F B i) := by
  refine le_min ?_ (by have := degree_after F B X i; omega)
  rcases (lost F B X).eq_empty_or_nonempty with h|⟨U, hu⟩
  · simp [h, branch]
  rw [← (losses s hu).2.2.2]
  apply card_le_card_of_injOn (fun V => key V B)
  · intro V hv
    exact (losses s (mem_branch.mp hv).1).2.1
  · intro V hv W hw eq
    obtain ⟨v, iv⟩ := mem_branch.mp hv
    obtain ⟨w, iw⟩ := mem_branch.mp hw
    exact (loss_edge _ _ _ _ v).unique (loss_edge _ _ _ _ w) (iv.trans iw.symm) eq

lemma loss_support (s : ¬close B X) (e : B \ X = {i,j}) (F : Family)
    (l : ℕ) (hl : l ∉ ({i,j} : Row)) : (branch (lost F B X) B l).card = 0 := by
  refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun U hu => hl ?_)
  obtain ⟨hv, hv'⟩ := mem_branch.mp hu
  rw [← e, ← hv']
  exact (losses s hv).1

lemma profile_after (s : ¬close B X) (e : B \ X = {i,j}) (ne : i ≠ j) (F : Family) :
    degree (live F X) B = lower (degree F B) i j
      (branch (lost F B X) B i).card (branch (lost F B X) B j).card := by
  funext l
  have h := degree_after F B X l
  unfold lower
  by_cases a : l = i
  · subst l
    simp [ne, ← h]
  by_cases b : l = j
  · subst l
    simp [ne.symm, ← h]
  rw [loss_support s e F l (by simp [a, b])] at h
  simp [a, b, ← h]

lemma two_sums (h : ∀ U ∈ Y, edge B U) (ij : ({i,j} : Row) ⊆ B)
    (ne : i ≠ j) (support : ∀ l, l ∉ ({i,j} : Row) → (branch Y B l).card = 0)
    (f : ℕ → ℤ) (g : ℕ → ℕ → ℤ) :
    (∑ U ∈ Y, f (key B U)) + overlap Y B g =
      ((branch Y B i).card : ℤ) * f i + ((branch Y B j).card : ℤ) * f j +
      (common Y B i j : ℤ) * (g i j + g j i) := by
  rw [split_value h, overlap_eq h]
  have zero (l : ℕ) (hl : l ∉ ({i,j} : Row)) (k : ℕ) : common Y B l k = 0 := by
    have := common_left h l k
    rw [support l hl] at this
    omega
  have restrict (l : ℕ) :
      ∑ k ∈ B, (common Y B l k : ℤ) * g l k =
        ∑ k ∈ ({i,j} : Row), (common Y B l k : ℤ) * g l k := by
    refine (sum_subset ij ?_).symm
    intro k _ hk
    simp [common_symm Y B l k, zero k hk l]
  congr 1
  · rw [← sum_subset ij (fun l _ hl => by simp [support l hl]), sum_pair ne]
  · have cut : ∀ l ∈ B, l ∉ ({i,j} : Row) →
        (∑ k ∈ B, (common Y B l k : ℤ) * g l k) = 0 := by
      intro l _ hl
      exact sum_eq_zero fun k _ => by simp [zero l hl k]
    rw [← sum_subset ij cut, sum_pair ne, restrict, restrict, sum_pair ne, sum_pair ne]
    simp [common_zero h, common_symm Y B j i, mul_add]

end Johnson
