/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:24:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ParallelPlacement

/-! # Contracting arbitrary sets of marked cuts in a centerless quotient -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open ArtinBraid BraidPadding Sphere Disk Disk.Intervals Disk.Cuts Function
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Double
variable {n m r i j k : ℕ}

open External External.Chord
variable {S T : Finset ℕ} {G : Type} [Group G]

theorem gap_mono (z : ℕ) : StrictMono (gap z) := by
  intro a b ab
  unfold gap
  split_ifs <;> omega

private theorem missing (ok : S ⊆ Finset.Icc 1 (n+1)) (hn : 0 < n) (small : S.card < n+1) :
    ∃ (z : Fin n) (k : ℕ), ∀ i ∈ S, i+k ≤ n+1 ∧ i+k ≠ z.val+1 := by
  have h : ¬Finset.Icc 1 (n+1) ⊆ S := by
    intro t
    have c := Finset.card_le_card t
    rw [Nat.card_Icc] at c
    omega
  obtain ⟨a,ha,b⟩ := Finset.not_subset.mp h
  obtain ⟨l,u⟩ := Finset.mem_Icc.mp ha
  rcases u.eq_or_lt with e|e
  · refine ⟨⟨0,hn⟩,1,fun i hi => ?_⟩
    have m := Finset.mem_Icc.mp (ok hi)
    have : i ≠ a := fun z => b (z ▸ hi)
    simp only
    omega
  refine ⟨⟨a-1,by omega⟩,0,fun i hi => ?_⟩
  have m := Finset.mem_Icc.mp (ok hi)
  have : i ≠ a := fun z => b (z ▸ hi)
  simp only
  omega

theorem placement (ok : S ⊆ Finset.Icc 1 (n+1)) (hn : 0 < n) (small : S.card < n+1) :
    ∃ T, Nonempty (Placement n T S) := by
  obtain ⟨z,k,h⟩ := missing ok hn small
  let g (i : ℕ) := if z.val < i+k then i+k-1 else i+k
  have e {i : ℕ} (hi : i ∈ S) : i+k = gap z (g i) ∧ g i ∈ Finset.Icc 1 n := by
    obtain ⟨m,l⟩ := h i hi
    have b := Finset.mem_Icc.mp (ok hi)
    rw [Finset.mem_Icc]
    unfold gap g
    split_ifs <;> omega
  let T := S.image g
  let u (i : S) : T := ⟨g i,Finset.mem_image_of_mem _ i.property⟩
  have mono : StrictMono u := by
    intro i j ij
    change g i < g j
    apply (gap_mono z).lt_iff_lt.mp
    rw [← (e i.property).1,← (e j.property).1]
    exact Nat.add_lt_add_right ij _
  have onto : Surjective u := by
    rintro ⟨j,t⟩
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp t
    exact ⟨⟨i,h⟩,rfl⟩
  let v := StrictMono.orderIsoOfSurjective u mono onto
  refine ⟨T,⟨z,k,v.symm,?_,?_⟩⟩
  · intro i
    obtain ⟨j,rfl⟩ := v.surjective i
    rw [v.symm_apply_apply]
    exact (e j.property).1
  intro j t
  obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp t
  exact (e h).2

/-- Any centerless image of the active twists is an image of the ordered
sphere group on precisely the active marks, with all intervals preserved. -/
theorem contract (ok : S ⊆ Finset.Icc 1 n) (size : S.card = m) (hm : 0 < m)
    (f : orderedMoving (n := n) r 1 S →* G) (onto : Surjective f)
    (center : ∀ u : G, (∀ v, Commute v u) → u = 1) :
    ∃ (e : (Finset.Icc 1 m : Finset ℕ) ≃o S) (q : Ordered r m →* G),
      Surjective q ∧ ∀ a b : (Finset.Icc 1 m : Finset ℕ), a < b →
        q (projection r _ (between m a b)) = f (edge n r (e a) (e b)) := by
  induction n generalizing S with
  | zero =>
    have t := Finset.card_le_card ok
    rw [Nat.card_Icc] at t
    omega
  | succ n ih =>
    have t := Finset.card_le_card ok
    rw [Nat.card_Icc] at t
    by_cases sm : S.card < n+1
    · obtain ⟨T,⟨d⟩⟩ := placement ok (by omega) sm
      obtain ⟨g,s,h⟩ := d.remove f onto center
      have sz : T.card = m := by
        simpa only [Fintype.card_coe, size] using Fintype.card_congr d.e.toEquiv
      obtain ⟨e,q,u,v⟩ := ih d.ok sz g s
      exact ⟨e.trans d.e,q,u,fun a b ab => (v a b ab).trans (h _ _ (e.strictMono ab))⟩
    have eq : S = Finset.Icc 1 (n+1) := Finset.eq_of_subset_of_card_le ok (by
      rw [Nat.card_Icc]; omega)
    subst S
    have em : m = n+1 := by omega
    rw [em]
    let D := orderedMoving (n := n+1) r 1 (Finset.Icc 1 (n+1))
    let q := (MonoidHom.id (Ordered r (n+1))).codRestrict D
      (fun x => by unfold D; rw [orderedMoving_top]; exact Subgroup.mem_top _)
    refine ⟨OrderIso.refl _,f.comp q,?_,?_⟩
    · intro x
      obtain ⟨p,rfl⟩ := onto x
      exact ⟨p.val,rfl⟩
    intro a b ab
    apply congrArg f
    apply Subtype.ext
    exact (edge_val _ _ ab |>.trans (reorder_one _)).symm

end Double

end CatLib.Frobenius.Growth
