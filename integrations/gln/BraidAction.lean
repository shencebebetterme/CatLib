/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:46:14 +08:00
-/
import integrations.gln.BraidWords
import integrations.gln.CyclotomicAction

/-! # The Teichmüller action on the full braid completion

Here we retain the full twist, since the disk relations allow a finite
central character. Use gln's braid relations directly on the completion
of CatLib's Artin presentation. Adapted from constantterm/gln, revision
9924a353b78b2920c20fdf585ae0e302d6206451,
AnabelianGeometry/GrothendieckTeichmuller/GroupTheory/BraidRelations/Action.lean
(Apache 2.0, see LICENSES/gln).
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Braids
open ArtinBraid BraidPadding External.Companion
open PadicSections.GrothendieckTeichmullerTheory
open PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open PadicSections.GrothendieckTeichmullerTheory.K

private theorem mem_closed_subgroup_of_tA_mem {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [TotallyDisconnectedSpace P] {m : ProfiniteInt₃} {f : F2}
    (hs : Function.Surjective (act m f)) (S : Subgroup P) (c : IsClosed (S : Set P)) {v s : P}
    (hv : lp v m ∈ S) (ht : tA (ph P f) (mu P m) v s ∈ S) : s ∈ S := by
  change (ev v (s ^ 2) f)⁻¹ * lp s m * ev v (s ^ 2) f ∈ S at ht
  have h2 : zp (s ^ 2) m = zp s m * zp s m := by rw [pow_two, mul_profinitePow_of_commute (Commute.refl s)]
  have hc : Commute s (zp s m) := commute_profinitePow_right (Commute.refl s) m
  have h3 : lp (s ^ 2) m = lp s m * lp s m := by
    have h4 := (hc.mul_right hc).eq
    rw [PadicSections.GrothendieckTeichmullerTheory.lp, PadicSections.GrothendieckTeichmullerTheory.lp, h2, pow_two]
    rw [mul_assoc _ s, ← mul_assoc s, h4]
    simp only [mul_assoc]
  have all : ∀ w, ev v (s ^ 2) w ∈ S := by
    intro w
    obtain ⟨w, rfl⟩ := hs w
    rw [act, ev_map]
    refine ev_mem S c ?_ ?_ w
    · rw [lp_map, ev_x]; exact hv
    · rw [map_mul, map_mul, map_inv, lp_map, ev_y, h3]
      convert S.mul_mem ht ht using 1
      group
  have h5 : s ^ 2 ∈ S := by simpa using all fy
  have h6 : lp s m ∈ S := by
    have := S.mul_mem (S.mul_mem (all f) ht) (S.inv_mem (all f))
    convert this using 1
    group
  rw [PadicSections.GrothendieckTeichmullerTheory.lp, ← h2] at h6
  exact (S.mul_mem_cancel_left (profinitePow_mem_of_isClosed S c h5 m)).1 h6

variable {n : ℕ} {m : ProfiniteInt₃} {f : F2}

abbrev Whole (n : ℕ) := Hat (GroupOn n)
def strands (n i : ℕ) : Whole n := Hat.of (letter n i)

theorem teich_action (n : ℕ) (a : IsGrothendieckTeichmullerPair m f) :
    ∃ u : Whole n →ₜ* Whole n, Function.Bijective u ∧
      (∀ i < n-1, u (strands n i) = sa (ph _ f) (mu _ m) (strands n) i) ∧
      ∀ k ≤ n, u (om (strands n) k) = lp (om (strands n) k) m := by
  have b : SatisfiesBraidRelations (n-1) (strands n) := letters Hat.of
  obtain ⟨b₁,b₂,b₃⟩ := D3Of_holds w1_holds₂ dy (d2 d1) (Whole n) (ph _ f) (mu _ m)
    (opP_holds m f ⟨a.der,a.two,a.three,a.bij⟩ _) (cabling_holds m f a _) _ _ b
  obtain ⟨g,hg⟩ := present (n := n) _ b₁
  let u : Whole n →ₜ* Whole n := Hat.lift g
  have e (i : ℕ) (hi : i < n-1) :
      u (strands n i) = sa (ph _ f) (mu _ m) (strands n) i :=
    (Hat.lift_of g (letter n i)).trans (hg i hi)
  have onto : Function.Surjective u := by
    let S := u.toMonoidHom.range
    have cl : IsClosed (S : Set (Whole n)) := (isCompact_range u.continuous).isClosed
    have hit (i : ℕ) (hi : i < n-1) : strands n i ∈ S := by
      apply mem_closed_subgroup_of_tA_mem a.bij.2 S cl (v := yy (strands n) i) _ ⟨_,e i hi⟩
      refine ⟨yy (strands n) i,?_⟩
      rw [map_yy u.toMonoidHom e i hi.le,b₂ i hi.le]
      rfl
    intro x
    refine hat_ind cl (fun w => ?_) x
    change w ∈ S.comap Hat.of
    refine PresentedGroup.generated_by _ _ (fun i => ?_) w
    change Hat.of (generator n i) ∈ S
    rw [← letter_rev i]
    exact hit _ (by omega)
  have : Group.FG (GroupOn n) := Group.fg_iff.mpr
    ⟨Set.range (generator n),by rw [generator,PresentedGroup.closure_range_of],Set.finite_range _⟩
  have inj := LvC_holds.hopf P1.p1_all _ u onto
  exact ⟨u,⟨inj,onto⟩,e,fun k hk =>
    (map_om u.toMonoidHom e k (by omega)).trans (b₃ k (by omega))⟩

end CatLib.Frobenius.Gln.Braids
