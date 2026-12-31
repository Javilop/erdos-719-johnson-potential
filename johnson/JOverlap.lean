import JCounts

open Finset
namespace Johnson

variable {F : Family} {B U V X : Row} {Y : Family} {i j : ℕ}

def related (B U V : Row) := U ≠ V ∧ key U B = key V B
instance (B U V : Row) : Decidable (related B U V) := by unfold related; infer_instance

def common (Y : Family) (B : Row) (i j : ℕ) : ℕ :=
  ∑ U ∈ branch Y B i, ((branch Y B j).filter (related B U)).card

def overlap (Y : Family) (B : Row) (f : ℕ → ℕ → ℤ) : ℤ :=
  ∑ U ∈ Y, ∑ V ∈ Y with related B U V, f (key B U) (key B V)

lemma common_eq (Y : Family) (B : Row) (i j : ℕ) :
    common Y B i j = ∑ U ∈ branch Y B i, ∑ V ∈ branch Y B j,
      if related B U V then (1:ℕ) else 0 := by
  unfold common
  simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.cast_id]

lemma common_symm (Y : Family) (B : Row) (i j : ℕ) :
    common Y B i j = common Y B j i := by
  rw [common_eq, common_eq, sum_comm]
  refine sum_congr rfl fun U _ => sum_congr rfl fun V _ => ?_
  have eq : related B U V ↔ related B V U := and_congr ne_comm eq_comm
  simp only [eq]

lemma common_left (h : ∀ U ∈ Y, edge B U) (i j : ℕ) :
    common Y B i j ≤ (branch Y B i).card := by
  have hc : ∀ U ∈ branch Y B i, ((branch Y B j).filter (related B U)).card ≤ 1 := by
    refine fun U _ => card_le_one.mpr ?_
    intro V hv X hx
    obtain ⟨av, _, kv⟩ := mem_filter.mp hv
    obtain ⟨ax, _, kx⟩ := mem_filter.mp hx
    obtain ⟨v, iv⟩ := mem_branch.mp av
    obtain ⟨x, ix⟩ := mem_branch.mp ax
    exact (h V v).unique (h X x) (iv.trans ix.symm) (kv.symm.trans kx)
  have := sum_le_sum hc
  simpa [common] using this

lemma common_le (h : ∀ U ∈ Y, edge B U) (i j : ℕ) :
    common Y B i j ≤ min (branch Y B i).card (branch Y B j).card :=
  le_min (common_left h i j) (by rw [common_symm]; exact common_left h j i)

lemma common_zero (h : ∀ U ∈ Y, edge B U) (i : ℕ) : common Y B i i = 0 := by
  unfold common
  refine sum_eq_zero fun U hu => card_eq_zero.mpr ?_
  obtain ⟨u, iu⟩ := mem_branch.mp hu
  refine eq_empty_iff_forall_notMem.mpr fun V hv => ?_
  obtain ⟨av, ne, kv⟩ := mem_filter.mp hv
  obtain ⟨v, iv⟩ := mem_branch.mp av
  exact ne ((h U u).unique (h V v) (iu.trans iv.symm) kv)

lemma split_sum {M : Type} [AddCommMonoid M] (h : ∀ U ∈ Y, edge B U) (f : Row → M) :
    ∑ U ∈ Y, f U = ∑ i ∈ B, ∑ U ∈ branch Y B i, f U :=
  (sum_fiberwise_of_maps_to (g := key B) (fun U hu => (h U hu).out.1) f).symm

lemma split_value (h : ∀ U ∈ Y, edge B U) (f : ℕ → ℤ) :
    ∑ U ∈ Y, f (key B U) = ∑ i ∈ B, ((branch Y B i).card : ℤ) * f i := by
  rw [split_sum h]
  refine sum_congr rfl fun i _ => ?_
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun _ hu => congrArg f (mem_branch.mp hu).2

theorem overlap_eq (h : ∀ U ∈ Y, edge B U) (f : ℕ → ℕ → ℤ) :
    overlap Y B f = ∑ i ∈ B, ∑ j ∈ B, (common Y B i j : ℤ) * f i j := by
  unfold overlap
  rw [split_sum h]
  refine sum_congr rfl fun i _ => ?_
  simp only [common, Nat.cast_sum, sum_mul]
  rw [sum_comm (s := B)]
  refine sum_congr rfl fun U hu => ?_
  rw [(mem_branch.mp hu).2, sum_filter, split_sum h]
  refine sum_congr rfl fun j _ => ?_
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  exact sum_congr rfl fun V hv => by rw [(mem_branch.mp hv).2]

end Johnson
