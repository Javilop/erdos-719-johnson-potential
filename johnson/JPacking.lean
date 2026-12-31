import JAverage

open Finset
namespace Johnson

variable {F : Family} {B U V X : Row} {T : Table}

def packing (P : Family) : Prop :=
  ∀ B ∈ P, ∀ U ∈ P, B ≠ U → ¬edge B U

/-- Average over closed-neighbourhood deletions, then recurse on one survivor family. -/
theorem Table.pack (h : T.passes F) :
    ∃ P ⊆ F, packing P ∧ T.phi F ≤ T.K * P.card := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with h0|hn
    · subst F
      exact ⟨∅, Subset.rfl, by simp [packing], by simp [Table.phi]⟩
    obtain ⟨X, hx, bound⟩ := exists_le_of_sum_le hn (Table.average h)
    have sub : live F X ⊆ F := filter_subset _ _
    have no : X ∉ live F X := fun m => (mem_live.mp m).2 (Or.inl rfl)
    have proper : live F X ⊂ F := ⟨sub, fun s => no (s hx)⟩
    obtain ⟨P, hp, pack, score⟩ := ih (live F X) proper (h.mono sub)
    have keep : ∀ B ∈ P, ¬close B X := fun _ hb => (mem_live.mp (hp hb)).2
    refine ⟨insert X P, insert_subset hx (hp.trans sub), ?_, ?_⟩
    · intro B hb U hu ne e
      rcases mem_insert.mp hb with rfl|b
      · rcases mem_insert.mp hu with rfl|u
        · exact ne rfl
        · exact keep _ u (Or.inr e.rev)
      · rcases mem_insert.mp hu with rfl|u
        · exact keep _ b (Or.inr e)
        · exact pack B b U u ne e
    · rw [card_insert_of_notMem (fun x => no (hp x)), Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      omega

lemma degree_bound {V : Row} (hv : ∀ U ∈ F, U ⊆ V) (hb : B ∈ F) (i : ℕ) :
    degree F B i ≤ V.card - B.card := by
  rw [← card_sdiff_of_subset (hv B hb)]
  apply card_le_card_of_injOn (fun U => key U B)
  · intro U hu
    obtain ⟨u, e⟩ := mem_nb.mp (mem_branch.mp hu).1
    exact mem_sdiff.mpr ⟨hv U u e.rev.out.1, e.rev.out.2.1⟩
  · intro U hu X hx eq
    obtain ⟨u, iu⟩ := mem_branch.mp hu
    obtain ⟨x, ix⟩ := mem_branch.mp hx
    exact (mem_nb.mp u).2.unique (mem_nb.mp x).2 (iu.trans ix.symm) eq

lemma edge_of_face {k : ℕ} (a : B.card = k) (b : U.card = k) (ne : B ≠ U)
    (l : V ⊆ B) (r : V ⊆ U) (t : V.card + 1 = k) : edge B U := by
  have s := card_le_card (subset_inter l r)
  have f := card_sdiff_add_card_inter B U
  have g := card_sdiff_add_card_inter U B
  rw [inter_comm U B] at g
  have m : (B \ U).card ≠ 0 := by
    intro ht
    have sub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp ht)
    exact ne (eq_of_subset_of_card_le sub (by omega))
  unfold edge
  omega

/-- Scaled version of the Johnson packing lemma. Only the finite tests
    on a single row are assumed. In the application k=4 and K=10^14. -/
theorem johnson {k : ℕ} {V : Row}
    (unif : ∀ B ∈ F, B ⊆ V ∧ B.card = k) (bound : V.card - k ≤ T.s)
    (cert : ∀ B ∈ F, ∀ d : Vec, (∀ i ∈ B, d i ≤ T.s) → (∀ i ∉ B, d i = 0) → T.OK B d) :
    ∃ P ⊆ F, (∀ B ∈ P, ∀ U ∈ P, B ≠ U →
      ∀ R : Row, R ⊆ B → R ⊆ U → R.card + 1 ≠ k) ∧
        (∑ B ∈ F, T.W B (degree F B)) ≤ T.K * P.card := by
  have good : T.passes F := by
    intro B hb d hd
    apply cert B hb d
    · intro i _
      have h := degree_bound (fun U hu => (unif U hu).1) hb i
      rw [(unif B hb).2] at h
      exact (hd i).trans (h.trans bound)
    · intro i hi
      have z : degree F B i = 0 := by
        apply card_eq_zero.mpr
        refine eq_empty_iff_forall_notMem.mpr fun U hu => hi ?_
        obtain ⟨u, eq⟩ := mem_branch.mp hu
        rw [← eq]
        exact (mem_nb.mp u).2.out.1
      exact Nat.eq_zero_of_le_zero ((hd i).trans z.le)
  obtain ⟨P, hp, pack, w⟩ := Table.pack good
  refine ⟨P, hp, ?_, w⟩
  intro B hb U hu ne R hl hr he
  exact pack B hb U hu ne
    (edge_of_face (unif B (hp hb)).2 (unif U (hp hu)).2 ne hl hr he)

end Johnson
