/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 08:32:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FrontRank

/-! # Two short diagonals at the same mark -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open ArtinBraid Disk Disk.Intervals Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n r : ℕ} {S : Finset ℕ}
    {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "T" => bothEnds (S := S) n r
local notation "F" => delta (homogeneous β)

open ArcIndex

theorem five_outer (size : 6 ≤ S.card) :
    ∃ a b c t z : S, Gap a b ∧ Gap b c ∧ c < t ∧ Gap t z ∧ ∀ u : S, a ≤ u ∧ u ≤ z := by
  let f := S.orderIsoOfFin rfl
  let a := f ⟨0,by omega⟩
  let b := f ⟨1,by omega⟩
  let c := f ⟨2,by omega⟩
  let t := f ⟨S.card-2,by omega⟩
  let z := f ⟨S.card-1,by omega⟩
  have ha : pos a = 0 := congrArg Fin.val (f.symm_apply_apply _)
  have hb : pos b = 1 := congrArg Fin.val (f.symm_apply_apply _)
  have hc : pos c = 2 := congrArg Fin.val (f.symm_apply_apply _)
  have ht : pos t = S.card-2 := congrArg Fin.val (f.symm_apply_apply _)
  have hz : pos z = S.card-1 := congrArg Fin.val (f.symm_apply_apply _)
  refine ⟨a,b,c,t,z,consecutive_pos (by omega),consecutive_pos (by omega),
    (ArcIndex.lt _ _).mpr (by omega),consecutive_pos (by omega),fun u => ?_⟩
  have := below u
  rw [ArcIndex.le,ArcIndex.le]
  omega

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

theorem outer_image (size : 6 ≤ S.card) {a t z : S} (at' : a < t) (tz : Gap t z)
    (ends : ∀ u : S, a ≤ u ∧ u ≤ z) :
    S.card ≤ 2 * imageDim (F a t) + 2 := by
  have zero : F a t (x z,1) = 0 := w.support a t z (at'.trans tz.lt).ne.symm tz.lt.ne.symm
  have lin (u : B) : F a t (u,0) = ((B.ρ (T a t) - 1) u,0) := by
    change (B.ρ _ u - (0 : ℂ) • β _,(0 : ℂ)) - (u,0) = (B.ρ _ u - u,0)
    simp
  rw [imageDim_eq zero lin]
  exact w.outer_rank size at' tz ends

theorem fan_pair (size : 6 ≤ S.card) (a t c : S) :
    2*S.card ≤ finrank ℂ ↥(LinearMap.ker (F a t) ⊓ LinearMap.ker (F a c)) + 8 := by
  let K := LinearMap.ker (F a t) ⊓ LinearMap.ker (F a c)
  let C := Submodule.span ℂ {(x c,(1 : ℂ))}
  let D := Submodule.span ℂ {(x t,(1 : ℂ))}
  have h := w.fan_count size a (K ⊔ C ⊔ D) (by
    intro i hi
    by_cases it : i = t
    · subst i
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    apply Submodule.mem_sup_left
    by_cases ic : i = c
    · subst i
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    exact Submodule.mem_sup_left ⟨w.support a t i hi it,w.support a c i hi ic⟩)
    (fun u f => Submodule.mem_sup_left (Submodule.mem_sup_left ⟨f t,f c⟩))
  have := Submodule.finrank_sup_add_finrank_inf_eq K C
  have := Submodule.finrank_sup_add_finrank_inf_eq (K ⊔ C) D
  have : finrank ℂ C = 1 := finrank_span_singleton (by simp : (x c,(1 : ℂ)) ≠ 0)
  have : finrank ℂ D = 1 := finrank_span_singleton (by simp : (x t,(1 : ℂ)) ≠ 0)
  change 2*S.card ≤ finrank ℂ K + 8
  omega

theorem pair_image (size : 6 ≤ S.card) (a t c : S) :
    2*S.card + imageDim (F a t) +
      finrank ℂ ↥(LinearMap.range (F a c) ⊓ LinearMap.ker (F a t)) ≤ finrank ℂ B + 9 := by
  let K := LinearMap.ker (F a t) ⊓ LinearMap.ker (F a c)
  let L := LinearMap.range (F a c) ⊓ LinearMap.ker (F a t)
  have bot : K ⊓ L = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨hk,⟨u,rfl⟩,_⟩
    exact w.rules.square a c u hk.2
  have d := Submodule.finrank_sup_add_finrank_inf_eq K L
  rw [bot,finrank_bot,add_zero] at d
  have := Submodule.finrank_mono
    (show K ⊔ L ≤ LinearMap.ker (F a t) from sup_le inf_le_left inf_le_right)
  have f : 2*S.card ≤ finrank ℂ K + 8 := w.fan_pair size a t c
  have e := LinearMap.finrank_range_add_finrank_ker (F a t)
  rw [finrank_prod,finrank_self] at e
  unfold imageDim
  change 2*S.card + _ + finrank ℂ L ≤ _
  omega

theorem double_band (size : 6 ≤ S.card) :
    3*S.card + S.card%2 ≤ finrank ℂ B + 12 := by
  obtain ⟨a,b,c,t,z,ab,bc,ct,tz,ends⟩ := five_outer size
  have := w.pair_image size a t c
  have := w.outer_image size ((ab.lt.trans bc.lt).trans ct) tz ends
  have := w.front_rank size ab bc tz ends
  omega

end WindowWitness
end CatLib.Frobenius.External.Chord
