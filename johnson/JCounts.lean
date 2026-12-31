import JStars

open Finset
namespace Johnson

variable {F : Family} {B U V X : Row}

lemma aligned (e : edge B U) (f : edge B V) (ne : U ≠ V)
    (hi : key B U = key B V) : key U V = key U B := by
  have hx : key U B ≠ key V B := fun h => ne (e.unique f hi h)
  have a := e.out
  have b := f.out
  have c := e.rev.out
  have d := f.rev.out
  unfold away at a b c d
  have g : away U V (key U B) := by unfold away; grind
  exact g.key_eq

lemma closed_branch (hB : B ∈ F) (e : edge B U) :
    insert B (branch (nb F B) B (key B U)) ⊆ insert U (branch (nb F U) U (key U B)) := by
  intro V hv
  rcases mem_insert.mp hv with rfl | hv
  · exact mem_insert.mpr (.inr (mem_branch.mpr ⟨mem_nb.mpr ⟨by assumption, e.rev⟩, rfl⟩))
  by_cases ne : U = V
  · exact mem_insert.mpr (Or.inl ne.symm)
  obtain ⟨n, hi⟩ := mem_branch.mp hv
  obtain ⟨h, f⟩ := mem_nb.mp n
  exact mem_insert.mpr (.inr (mem_branch.mpr
    ⟨mem_nb.mpr ⟨h, e.sameDrop f ne hi.symm⟩, aligned e f ne hi.symm⟩))

lemma no_self (F : Family) (B : Row) (i : ℕ) : B ∉ branch (nb F B) B i := by
  intro h
  exact (mem_nb.mp (mem_branch.mp h).1).2.ne rfl

theorem face_degree (hb : B ∈ F) (hu : U ∈ F) (e : edge B U) :
    degree F B (key B U) = degree F U (key U B) := by
  have same := Subset.antisymm (closed_branch hb e) (closed_branch hu e.rev)
  have h := congrArg card same
  rw [card_insert_of_notMem (no_self _ _ _), card_insert_of_notMem (no_self _ _ _)] at h
  exact Nat.succ.inj h

lemma remove_partition (e : edge B U) :
    (nb F U).card = degree F U (key U B) + (twins F B U).card + (turns F B U).card := by
  rw [twins_symm e]
  let R := branch (nb F U) U (key U B)
  have cover : nb F U = (R ∪ twins F U B) ∪ turns F B U := by
    ext X
    simp only [R, mem_union, mem_turns, mem_twins, mem_branch]
    by_cases h : X ∈ nb F U
    · have g := (mem_nb.mp h).2
      rw [triangle e.rev g]
      by_cases he : X = B <;> grind
    · simp [h]
  have first : Disjoint R (twins F U B) := by
    refine disjoint_left.mpr fun X hX ht => ?_
    exact (twins.tri ht e.rev).2.2.2 (mem_branch.mp hX).2.symm
  have last : Disjoint (R ∪ twins F U B) (turns F B U) := by
    refine disjoint_left.mpr fun X hX ht => ?_
    obtain ⟨n, hx⟩ := mem_turns.mp ht
    apply hx
    apply (triangle e.rev (mem_nb.mp n).2).2
    rcases mem_union.mp hX with hr|hc
    · exact Or.inl (mem_branch.mp hr).2.symm
    · exact Or.inr (mem_twins.mp hc).2.2
  exact (congrArg card cover).trans (by
    rw [card_union_of_disjoint last, card_union_of_disjoint first]
    rfl)

/-- Fix B → U and a simultaneous alternative V. Among choices X removing U
    but sparing B, the ones removing V are the other entries of its branch. -/
theorem twin_turns (e : edge B U) (h : V ∈ twins F B U) :
    {X ∈ turns F B U | close V X} =
      (branch (nb F U) U (key B V)).erase V := by
  obtain ⟨uv, hj, hx, ne⟩ := twins.tri h e
  have neq := (twins.tri (twins.rev h e) e.rev).2.2.2
  ext X
  simp only [mem_filter, mem_turns, mem_erase, mem_branch]
  by_cases hn : X ∈ nb F U
  · have g := (mem_nb.mp hn).2
    rw [triangle uv g, triangle e.rev g]
    have sep : X ≠ V → key U X = key B V → key X U ≠ key B U := by
      intro hxv hk hz
      exact hxv (g.unique uv (hk.trans hj.symm) (hz.trans hx.symm))
    by_cases he : X = V <;> grind
  · simp [hn]

lemma twin_count (e : edge B U) (h : V ∈ twins F B U) :
    {X ∈ turns F B U | close V X}.card + 1 = degree F U (key B V) := by
  rw [twin_turns e h]
  have n := (mem_twins.mp (twins.rev h e)).1
  exact card_erase_add_one (mem_branch.mpr ⟨n, (twins.tri h e).2.1⟩)

end Johnson
