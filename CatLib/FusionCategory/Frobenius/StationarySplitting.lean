/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 04:57:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BendSplitting
public import CatLib.FusionCategory.Frobenius.BraidFunctor

/-! # Splitting colored blocks with one stationary strand

A fully faithful braided functor identifies all the multiplicity spaces
in its image. Bending the stationary strand gives an ordinary braid
action with a different source.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Slots
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid Sphere Boundary DualBlock
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {C D : Type 1} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
    [Category.{0} D] [FusionCategory ℂ D] [BraidedCategory D]

theorem splitting_on_image (J : D ⥤ C) [J.Additive] [J.Linear ℂ] [J.Braided] [J.Full] [J.Faithful]
    (ss : BraidSplitting D) (X S : D) (n : ℕ) :
    (multiplicities (J.obj X) (J.obj S) n).IsSemisimpleRepresentation := by
  let p := DiskMap.mapPowerIso J X n
  let e := LinearEquiv.ofBijective
    (J.mapLinearMap ℂ (X := S) (Y := BraidPadding.word X n))
    ⟨J.map_injective,J.map_surjective⟩
  let f := e ≪≫ₗ Linear.homCongr ℂ (Iso.refl _) p.symm
  refine by_embedding _ _ f.symm.toLinearMap f.symm.injective ?_ (all_braids X S ss n)
  intro g x
  obtain ⟨y,rfl⟩ := f.surjective x
  change f.symm (f y ≫ BraidPadding.move (J.obj X) g) = f.symm (f y) ≫ BraidPadding.move X g
  rw [f.symm_apply_apply]
  apply f.injective
  rw [f.apply_symm_apply]
  have eq : p.hom ≫ J.map (BraidPadding.move X g) = BraidPadding.move (J.obj X) g ≫ p.hom :=
    DiskMap.move_square J X g
  change ((𝟙 _ ≫ J.map y) ≫ p.inv) ≫ BraidPadding.move (J.obj X) g =
    (𝟙 _ ≫ J.map (y ≫ BraidPadding.move X g)) ≫ p.inv
  apply (cancel_mono p.hom).mp
  rw [J.map_comp,Category.assoc,← eq,Category.assoc,p.inv_hom_id_assoc,Category.assoc,
    Category.assoc,p.inv_hom_id,Category.comp_id]

theorem splitting_with_stationary (X : C) (n : ℕ)
    (ss : (multiplicities X (𝟙_ C ⊗ (ᘁX : C)) n).IsSemisimpleRepresentation) :
    Representation.IsSemisimpleRepresentation ((multiplicities X (𝟙_ C) (n+1)).comp
      ((BraidPadding.addStrand n).comp (endpointPerm n).ker.subtype)) := by
  let e := tensorRightHomLinearEquiv ℂ (𝟙_ C) (ᘁX : C) X (BraidPadding.word X n)
  refine by_embedding _ _ e.symm.toLinearMap e.symm.injective ?_
    (normal_restriction _ (endpointPerm n).ker ss)
  intro g x
  obtain ⟨y,rfl⟩ := e.surjective x
  change e.symm (e y ≫ BraidPadding.move X (BraidPadding.addStrand n g.val)) =
    e.symm (e y) ≫ BraidPadding.move X g.val
  rw [e.symm_apply_apply,BraidPadding.move_addStrand]
  apply e.injective
  rw [e.apply_symm_apply]
  exact (tensorRightHomEquiv_naturality y (BraidPadding.move X g.val)).symm

theorem splitting_colored_step {I : Type*} [Fintype I] (F : I → C)
    (J : D ⥤ C) [J.Additive] [J.Linear ℂ] [J.Braided] [J.Full] [J.Faithful]
    (ss : BraidSplitting D) (X A : D) (hx : J.obj X = ⨁ F)
    (ha : J.obj A = 𝟙_ C ⊗ (ᘁ(⨁ F) : C)) {n : ℕ} (w : Fin (n+1) → I) :
    Representation.IsSemisimpleRepresentation ((firstAction F w).comp (pureStep w)) := by
  have h := splitting_on_image J ss X A n
  rw [hx,ha] at h
  refine by_embedding _ _ (ColoredBraid.inclusion w ℂ F (𝟙_ C)) (inclusion_injective w ℂ F (𝟙_ C)) ?_
    (splitting_with_stationary _ _ h)
  exact fun g => intertwine w ℂ F (𝟙_ C) (pureStep w g)

end CatLib.Frobenius.Disk.Slots
