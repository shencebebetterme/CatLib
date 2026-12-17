/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:49:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FullPeriod
public import CatLib.FusionCategory.Frobenius.ProductSlide
public import CatLib.FusionCategory.Frobenius.AdjointDual

/-! # Disk twists becoming trivial on the sphere

For twist-free labels the full twist on invariant tensors is trivial.
Sliding the twist across an invariant tensor treats the complement
of a single mark. Conjugation moves that mark to any position.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidPadding
open CategoryTheory MonoidalCategory ArtinBraid Limits FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

inductive OuterTwist : {n : ℕ} → GroupOn n → Prop
  | full (n : ℕ) : OuterTwist (fullTwist n)
  | complement (n : ℕ) : OuterTwist (addStrand n (fullTwist n))
  | conjugate {n : ℕ} {b : GroupOn n} (h : OuterTwist b) (a : GroupOn n) :
      OuterTwist (a * b * a⁻¹)

variable {n : ℕ}

theorem OuterTwist.disk {b : GroupOn n} (h : OuterTwist b) : DiskTwist b := by
  induction h with
  | full n => exact .full n
  | complement n => exact .add (.full n)
  | conjugate _ a ih => exact ih.conjugate a

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (t : BraidingTwist C) (hs : Slides t) (X : C) (ht : t.θ.hom.app X = 𝟙 X)

include ht in
theorem twist_free_full (n : ℕ) :
    move X (fullTwist n) = t.θ.hom.app (word X n) := by
  have h := full_balance X t n
  rw [ht] at h
  erw [powerMap_id,Category.comp_id] at h
  exact h

include ht hs in
theorem outer_action {b : GroupOn n} (h : OuterTwist b) :
    braidMultiplicityAction ℂ X (𝟙_ C) n b = 1 := by
  induction h with
  | full n =>
    apply LinearMap.ext
    intro v
    change v ≫ move X (fullTwist n) = v
    rw [twist_free_full t X ht]
    simpa only [Functor.id_map,Functor.id_obj,twist_tensorUnit t,Category.id_comp] using
      t.θ.hom.naturality v
  | complement n =>
    apply LinearMap.ext
    intro v
    change v ≫ move X (addStrand n (fullTwist n)) = v
    rw [move_addStrand,twist_free_full t X ht,hs,ht,whiskerLeft_id,Category.comp_id]
  | conjugate _ a ih =>
    rw [map_mul,map_mul,ih,mul_one,← map_mul,mul_inv_cancel,map_one]

open ColoredBraid
include hs in
theorem colored_outer {I : Type*} (F : I → C) [HasBiproduct F]
    (hf : t.θ.hom.app (⨁ F) = 𝟙 _) (w : Fin n → I)
    (b : stabilizer w) (h : OuterTwist b.val) :
    multiplicityAction w ℂ F (𝟙_ C) b = 1 := by
  apply LinearMap.ext
  intro v
  apply inclusion_injective w ℂ F (𝟙_ C)
  rw [intertwine,outer_action t hs _ hf h]
  rfl

end CatLib.Frobenius.BraidPadding
