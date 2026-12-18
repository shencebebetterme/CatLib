/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:14:50 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Normal
public import CatLib.TensorCategory.Module.RelativeCenterAdjoint
public import CatLib.CategoryTheory.Monoidal.Duality.BiproductDuality
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing

/-! # Comparing the adjoints at the tensor unit -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

open Category RelativeCenter Functor.Monoidal
namespace TensorFunctor
section
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [RigidCategory C] {F : C ⥤ D} [F.Monoidal] {L R : D ⥤ C} (a : L ⊣ F) (b : F ⊣ R)

def unitDualHom (X : C) :
    (X ⟶ ᘁ(L.obj (𝟙_ D))) ≃ (X ⟶ R.obj (𝟙_ D)) :=
  (Iso.homCongr (Iso.refl _) (ρ_ _).symm).trans <|
    (tensorLeftHomEquiv _ _ (L.obj (𝟙_ D)) _).symm.trans <|
      (tensorHomEquiv a _ X (𝟙_ C)).trans <|
        (Iso.homCongr (λ_ _) (εIso F).symm).trans <| b.homEquiv _ _

theorem unitDualHom_natural {X Y : C} (f : X ⟶ Y) (g : Y ⟶ ᘁ(L.obj (𝟙_ D))) :
    unitDualHom a b X (f ≫ g) = f ≫ unitDualHom a b Y g := by
  simp only [unitDualHom,Equiv.trans_apply,Iso.homCongr_apply,Iso.refl_inv,Iso.symm_hom,
    id_comp,assoc,tensorLeftHomEquiv_symm_naturality,tensorHomEquiv_apply,Functor.map_comp]
  rw [← Adjunction.homEquiv_naturality_left]
  erw [← Functor.LaxMonoidal.μ_natural_right_assoc, ← whisker_exchange_assoc (a.unit.app (𝟙_ D)) (F.map f),
    ← leftUnitor_inv_naturality_assoc]

/-- Coinduction of the unit is dual to induction of the unit. -/
def unitDualIso : (ᘁ(L.obj (𝟙_ D)) : C) ≅ R.obj (𝟙_ D) := by
  let u := unitDualHom a b _ (𝟙 _)
  have : IsIso u := by
    apply isIso_of_yoneda_map_bijective
    intro X
    have eq : (fun f : X ⟶ _ => f ≫ u) = unitDualHom a b X := by
      funext f
      simpa [u] using (unitDualHom_natural a b f (𝟙 _)).symm
    rw [eq]
    exact (unitDualHom a b X).bijective
  exact asIso u

end
end TensorFunctor

theorem IsSumOfTensorUnits.pair {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] {X Y : C} [p : ExactPairing X Y] :
    IsSumOfTensorUnits X ↔ IsSumOfTensorUnits Y := by
  constructor
  · rintro ⟨n,⟨e⟩⟩
    let V (_ : Fin n) := 𝟙_ C
    let : ExactPairing (𝟙_ C) (𝟙_ C) := exactPairingUnit
    let := exactPairingBiproduct V V
    exact ⟨n,⟨rightDualIso p (exactPairingCongrLeft e)⟩⟩
  · rintro ⟨n,⟨e⟩⟩
    let V (_ : Fin n) := 𝟙_ C
    let : ExactPairing (𝟙_ C) (𝟙_ C) := exactPairingUnit
    let := exactPairingBiproduct V V
    exact ⟨n,⟨leftDualIso p (exactPairingCongrRight e)⟩⟩

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [TensorCategory k C] [TensorCategory k D] {F : C ⥤ D}

theorem IsNormalTensorFunctor.iff_right [F.Additive] [F.Monoidal] {L R : D ⥤ C}
    (a : L ⊣ F) (b : F ⊣ R) :
    IsNormalTensorFunctor F ↔ tensorKernel F (R.obj (𝟙_ D)) := by
  let := b.isLeftAdjoint
  let : ExactPairing (R.obj (𝟙_ D)) (L.obj (𝟙_ D)) :=
    exactPairingCongrLeft (TensorFunctor.unitDualIso a b).symm
  let := mapExactPairing F (R.obj (𝟙_ D)) (L.obj (𝟙_ D))
  exact (iff_left k a).trans IsSumOfTensorUnits.pair.symm

end CatLib
