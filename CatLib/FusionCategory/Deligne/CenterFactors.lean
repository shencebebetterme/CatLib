/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:15:44 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.CenterLinear
public import CatLib.FusionCategory.Deligne.CenterMatrix
public import CatLib.FusionCategory.Deligne.Nondegenerate

/-! # The two central inclusions in a Deligne product

The embeddings `Z(C) → Z(C ⊠ D) ← Z(D)` are defined without any choice
of braidings on `C` or `D`. To check fullness in the first variable,
write a morphism on carriers as `f ⊗ₜ id` and test the crossing square
against `(U,𝟙)`. The second inclusion is treated symmetrically.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
open scoped TensorProduct
namespace CatLib.DeligneTensorProduct
universe u
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory productBraiding
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (k : Type u) [Field k] [IsAlgClosed k] (C D : Type (u+1)) [Category.{u} C] [Category.{u} D]
  [FusionCategory k C] [FusionCategory k D]
local notation "L" => LinearTensorProduct k C D
local notation "Q" => FusionProduct k C D
local notation "E" => LinearTensorProduct.centerExterior k C D

/-- The first central factor before taking the additive envelope. -/
abbrev centerPureLeft : Center C ⥤ Center L := Prod.sectL (Center C) (𝟙_ (Center D)) ⋙ E

/-- The second central factor before taking the additive envelope. -/
abbrev centerPureRight : Center D ⥤ Center L := Prod.sectR (𝟙_ (Center C)) (Center D) ⋙ E

instance : (centerPureLeft k C D).Additive where
  map_add := fun {_ _ f g} => Center.ext _ _ (TensorProduct.add_tmul f.f g.f (𝟙 (𝟙_ D)))

instance : (centerPureRight k C D).Additive where
  map_add := fun {_ _ f g} => Center.ext _ _ (TensorProduct.tmul_add (𝟙 (𝟙_ C)) f.f g.f)

instance : (centerPureLeft k C D).Linear k where
  map_smul f r := Center.ext _ _ (TensorProduct.smul_tmul' r f.f (𝟙 (𝟙_ D)))

instance : (centerPureRight k C D).Linear k where
  map_smul f r := by
    apply Center.ext
    change 𝟙 (𝟙_ C) ⊗ₜ[k] (r • f.f) = r • (𝟙 (𝟙_ C) ⊗ₜ[k] f.f)
    exact TensorProduct.tmul_smul r _ _

instance : (centerPureLeft k C D).Full where
  map_surjective {X Y} f := by
    let F := Prod.sectL C (𝟙_ D) ⋙ LinearTensorProduct.exterior k C D
    obtain ⟨g,hg⟩ := F.map_surjective (X := X.1) (Y := Y.1) f.f
    refine ⟨⟨g, fun U => ?_⟩, Center.ext _ _ hg⟩
    have e := f.comm (⟨U,𝟙_ D⟩ : L)
    erw [← hg] at e
    let I := 𝟙_ D
    change (((g ⊗ₘ 𝟙 U) ≫ (Y.2.β U).hom) ⊗ₜ[k]
        ((𝟙 I ⊗ₘ 𝟙 I) ≫ (λ_ I).hom ≫ (ρ_ I).inv)) =
      ((X.2.β U).hom ≫ (𝟙 U ⊗ₘ g)) ⊗ₜ[k]
        (((λ_ I).hom ≫ (ρ_ I).inv) ≫ (𝟙 I ⊗ₘ 𝟙 I)) at e
    have w : (λ_ I).hom ≫ (ρ_ I).inv = 𝟙 (I ⊗ I) := by rw [unitors_equal, Iso.hom_inv_id]
    rw [w, id_tensorHom_id, Category.comp_id, tensorHom_id, id_tensorHom] at e
    let : Simple I := FusionCategory.simpleUnit k
    let : Simple (I ⊗ I) := Simple.of_iso (λ_ I)
    obtain ⟨φ,h⟩ := Module.Projective.exists_dual_eq_one k (id_nonzero (I ⊗ I))
    let T := (TensorProduct.rid k (X.1 ⊗ U ⟶ U ⊗ Y.1)).toLinearMap.comp (φ.lTensor _)
    simpa [T,h] using congrArg T e

instance : (centerPureRight k C D).Full where
  map_surjective {X Y} f := by
    let F := Prod.sectR (𝟙_ C) D ⋙ LinearTensorProduct.exterior k C D
    obtain ⟨g,hg⟩ := F.map_surjective (X := X.1) (Y := Y.1) f.f
    refine ⟨⟨g, fun U => ?_⟩, Center.ext _ _ hg⟩
    have e := f.comm (⟨𝟙_ C,U⟩ : L)
    erw [← hg] at e
    let I := 𝟙_ C
    change (((𝟙 I ⊗ₘ 𝟙 I) ≫ (λ_ I).hom ≫ (ρ_ I).inv) ⊗ₜ[k]
        ((g ⊗ₘ 𝟙 U) ≫ (Y.2.β U).hom)) =
      (((λ_ I).hom ≫ (ρ_ I).inv) ≫ (𝟙 I ⊗ₘ 𝟙 I)) ⊗ₜ[k]
        ((X.2.β U).hom ≫ (𝟙 U ⊗ₘ g)) at e
    have w : (λ_ I).hom ≫ (ρ_ I).inv = 𝟙 (I ⊗ I) := by rw [unitors_equal, Iso.hom_inv_id]
    rw [w, id_tensorHom_id, Category.comp_id, tensorHom_id, id_tensorHom] at e
    let : Simple I := FusionCategory.simpleUnit k
    let : Simple (I ⊗ I) := Simple.of_iso (λ_ I)
    obtain ⟨φ,h⟩ := Module.Projective.exists_dual_eq_one k (id_nonzero (I ⊗ I))
    let T := (TensorProduct.lid k (X.1 ⊗ U ⟶ U ⊗ Y.1)).toLinearMap.comp (φ.rTensor _)
    simpa [T,h] using congrArg T e

/-- The inclusion `Z(C) → Z(C ⊠ D)`. -/
abbrev centerLeft : Center C ⥤ Center Q := centerPureLeft k C D ⋙ AdditiveEnvelope.centerEmbedding L

/-- The inclusion `Z(D) → Z(C ⊠ D)`. -/
abbrev centerRight : Center D ⥤ Center Q := centerPureRight k C D ⋙ AdditiveEnvelope.centerEmbedding L

instance : (centerLeft k C D).Faithful where
  map_injective {X Y f g} e := by
    let := (leftFullyFaithful k C D).faithful
    exact Center.ext _ _ ((leftFactor k C D).map_injective
      (show (leftFactor k C D).map f.f = (leftFactor k C D).map g.f from congrArg Center.Hom.f e))

instance : (centerRight k C D).Faithful where
  map_injective {X Y f g} e := by
    let := (rightFullyFaithful k C D).faithful
    exact Center.ext _ _ ((rightFactor k C D).map_injective
      (show (rightFactor k C D).map f.f = (rightFactor k C D).map g.f from congrArg Center.Hom.f e))

omit [IsAlgClosed k] in
/-- The monodromy between objects of the two central images is the identity. -/
theorem centerFactors_centralize (X : Center C) (Y : Center D) :
    Centralizes ((centerLeft k C D).obj X) ((centerRight k C D).obj Y) := by
  apply (centralizes_map_iff (AdditiveEnvelope.centerEmbedding L)
    ((centerPureLeft k C D).obj X) ((centerPureRight k C D).obj Y)).mpr
  apply Center.ext
  exact congrArg₂ (TensorProduct.tmul k)
    (congrArg Center.Hom.f (show (β_ X (𝟙_ (Center C))).hom ≫ (β_ _ _).hom = 𝟙 _ from
      (Centralizes.unit_left X).symm))
    (congrArg Center.Hom.f (show (β_ (𝟙_ (Center D)) Y).hom ≫ (β_ _ _).hom = 𝟙 _ from
      Centralizes.unit_left Y))

end CatLib.DeligneTensorProduct
