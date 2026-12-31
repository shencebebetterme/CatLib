/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:18:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FullBoundaryCriterion
public import CatLib.FusionCategory.Frobenius.PacketFaceKey

/-! # Finitely many face conditions for an ordered representation -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Association.Blocks
open ArtinBraid BraidPadding Disk Disk.Intervals Disk.Cuts Sphere External Function
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 470000

variable {n m i j k l d r : ℕ}
open Boundary groupCohomology Module Chord
variable {A : Finset ℕ}

open AffineImage PacketTest

variable {B : Rep.{0} ℂ (Ordered r n)} (b : cocycles₁ B)

theorem along_of_key {f h : Face n} (key : faceKey h = faceKey f)
    (exact_h : TrivialAlong b (h.branch r).subtype) :
    TrivialAlong b (f.branch r).subtype := by
  obtain ⟨v,hv⟩ := exact_h
  obtain ⟨g,hg⟩ := cut_conjugate (orderedMoving_top n r) key
  refine ⟨(transform b g.val)⁻¹ v,fun x => ?_⟩
  have mem : x.val ∈ orderedMoving (n := n) r 1 (Finset.Icc 1 n) := by
    rw [orderedMoving_top]; trivial
  have y : g.val * x.val * g.val⁻¹ ∈ h.branch r := hg ⟨x.val,mem⟩ x.property
  have eq : transform b (g.val * x.val * g.val⁻¹) v = v := by
    change B.ρ _ v - b _ = v
    rw [← show B.ρ (g.val*x.val*g.val⁻¹) v - v = b (g.val*x.val*g.val⁻¹) from hv ⟨_,y⟩,sub_sub_cancel]
  rw [map_mul,map_mul,map_inv,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply] at eq
  have e := (transform b g.val).injective (eq.trans
    ((transform b g.val).apply_symm_apply v).symm)
  change B.ρ x.val _ - b x.val = _ at e
  exact (sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp e).trans (add_comm _ _)))

theorem finite_faces (n : ℕ) :
    ∃ s : Finset (Face n), ∀ {B : Rep.{0} ℂ (Ordered r n)} (b : cocycles₁ B),
      (∀ f ∈ s, TrivialAlong b (f.branch r).subtype) →
      ∀ f : Face n, TrivialAlong b (f.branch r).subtype := by
  obtain ⟨s,hs⟩ := finite_keys n (Finset.Icc 1 n)
  refine ⟨s,fun b w f => ?_⟩
  obtain ⟨h,mem,e⟩ := hs f
  exact along_of_key b e (w h mem)

end CatLib.Frobenius.Growth.Association.Blocks
