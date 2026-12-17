/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 05:04:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.StationarySplitting
public import CatLib.FusionCategory.Frobenius.SmallBraids
public import CatLib.FusionCategory.Frobenius.Braided
public import CatLib.TensorCategory.Braided.Twist

/-! # Equivalence of pure braid splitting with its modular case

Given a braided functor and an arbitrary map into the image of a tensor
power, postcomposition by the endomorphisms upstairs gives a semisimple
subrepresentation containing that map. This allows descent through
the braided spherical cover even for a source that has not been lifted.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Limits ArtinBraid FusionCenter Disk.Slots BraidPadding
open Representation
open scoped Classical MonoidAlgebra
attribute [local instance] Abelian.hasFiniteBiproducts FusionCategory.center centerRigid
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

namespace Disk.Slots
variable {C D : Type 1} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
    [Category.{0} D] [FusionCategory ℂ D] [BraidedCategory D]

theorem splitting_on_image_arbitrary (F : C ⥤ D) [F.Additive] [F.Linear ℂ] [F.Braided]
    (h : BraidSplitting C) (X : C) (Y : D) (n : ℕ) :
    (multiplicities (F.obj X) Y n).IsSemisimpleRepresentation := by
  let p := DiskMap.mapPowerIso F X n
  let σ := multiplicities X (word X n) n
  let ρ := multiplicities (F.obj X) Y n
  let f (v : Y ⟶ word (F.obj X) n) : (word X n ⟶ word X n) →ₗ[ℂ] (Y ⟶ word (F.obj X) n) :=
    (Linear.rightComp ℂ Y p.inv).comp
      ((Linear.leftComp ℂ _ (v ≫ p.hom)).comp (F.mapLinearMap ℂ (X := word X n) (Y := word X n)))
  have nat (v) (g) (a) : f v (σ g a) = ρ g (f v a) := by
    have eq : p.hom ≫ F.map (move X g) = move (F.obj X) g ≫ p.hom :=
      DiskMap.move_square F X g
    change ((v ≫ p.hom) ≫ F.map (a ≫ move X g)) ≫ p.inv =
      (((v ≫ p.hom) ≫ F.map a) ≫ p.inv) ≫ move (F.obj X) g
    apply (cancel_mono p.hom).mp
    simp only [F.map_comp,Category.assoc,← eq,p.inv_hom_id,p.inv_hom_id_assoc,Category.comp_id]
  let u (v) := IntertwiningMap.equivLinearMapAsModule σ ρ
    ((f v).intertwiningMap_of_isIntertwiningMap σ ρ (nat v))
  apply (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mpr
  refine isSemisimpleModule_of_isSemisimpleModule_submodule'
    (p := fun v => LinearMap.range (u v)) ?_ ?_
  · intro v
    have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mp (all_braids X (word X n) h n)
    exact IsSemisimpleModule.range _
  apply top_unique
  intro x _
  let v := ρ.asModuleEquiv x
  apply (le_iSup (fun y => LinearMap.range (u y)) v)
  refine ⟨σ.asModuleEquiv.symm (𝟙 (word X n)),?_⟩
  apply ρ.asModuleEquiv.injective
  change ((v ≫ p.hom) ≫ F.map (𝟙 (word X n))) ≫ p.inv = v
  rw [F.map_id,Category.comp_id,Category.assoc,p.hom_inv_id,Category.comp_id]

theorem pure_of_center (ss : PureSplitting (Center C)) : PureSplitting C := by
  let : (Center.ofBraided C).Additive := ⟨by intros; exact Center.ext _ _ rfl⟩
  let : (Center.ofBraided C).Linear ℂ := ⟨by intros; exact Center.ext _ _ rfl⟩
  let : (Center.ofBraided C).Faithful := centerOfBraidedFullyFaithful.faithful
  apply braid_iff_pure.mp
  intro X S _ n
  let e := DiskMap.mapPowerIso (Center.ofBraided C) X n
  let f := (Linear.rightComp ℂ _ e.inv).comp
    ((Center.ofBraided C).mapLinearMap ℂ (X := S) (Y := word X n))
  refine by_embedding _ _ f ?_ ?_ (all_braids _ _ (braid_iff_pure.mpr ss) n)
  · intro x y h
    exact (Center.ofBraided C).map_injective ((cancel_mono e.inv).mp h)
  intro g a
  have eq : e.hom ≫ (Center.ofBraided C).map (move X g) =
      move ((Center.ofBraided C).obj X) g ≫ e.hom := DiskMap.move_square _ X g
  change (Center.ofBraided C).map (a ≫ move X g) ≫ e.inv =
    ((Center.ofBraided C).map a ≫ e.inv) ≫ move ((Center.ofBraided C).obj X) g
  apply (cancel_mono e.hom).mp
  simp only [Functor.map_comp,Category.assoc,← eq,e.inv_hom_id,e.inv_hom_id_assoc,Category.comp_id]

end Disk.Slots

namespace External
open BalancedCover
open scoped CatLib.BalancedCover.Cover
attribute [local instance] forgetMonoidal

def CenterBraids : Prop :=
  ∀ (C : Type 1) [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    (p : PivotalStructure C), p.IsSpherical → PureSplitting (Center C)

theorem CenterBraids.pure (h : CenterBraids) : PureBraids := by
  intro C _ _
  let := SimpleClass.fintype ℂ C
  let := coverBraiding C
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses C)
  let : BraidedFusionCategory ℂ (Cover C) := BraidedFusionCategory.ofExisting ℂ _
  have s := pure_of_center (C := Cover C) (h _ (coverPivotal C) (coverPivotal_spherical C))
  let F := SphericalCover.forget (SphericalCover.fourthSquare (comparison (C := C)))
  let : F.Braided := {
    braided := by
      intro X Y
      change 𝟙 _ ≫ (β_ X.obj Y.obj).hom = (β_ X.obj Y.obj).hom ≫ 𝟙 _
      rw [Category.id_comp,Category.comp_id] }
  apply braid_iff_pure.mp
  intro X S _ n
  exact splitting_on_image_arbitrary F (braid_iff_pure.mpr s)
    (⟨X,BalancedCover.lift C X⟩ : Cover C) S n

theorem ModularPureBraids.centers (h : ModularPureBraids) : CenterBraids := by
  intro C _ _ _ p hs
  let : BraidedFusionCategory ℂ (Center C) := BraidedFusionCategory.ofExisting ℂ _
  exact h.splitting _ (ribbonCenterOfSpherical ℂ p hs) (centerRibbon_isModular p hs)

theorem pureBraids_iff_modular : PureBraids ↔ ModularPureBraids :=
  ⟨PureBraids.modular,fun h => h.centers.pure⟩

theorem pureBraids_iff_centers : PureBraids ↔ CenterBraids :=
  ⟨fun h => h.modular.centers,CenterBraids.pure⟩

end External
end CatLib.Frobenius
