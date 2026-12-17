/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:28:17 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneKernel
public import CatLib.TensorCategory.Module.HochschildFaces
public import CatLib.TensorCategory.Module.FusionInternalHom
public import CatLib.TensorCategory.Center.Finite

/-! # The canonical algebra as the duality kernel (EGNO 7.22.7)

This computes degrees zero and one of the internal Hochschild complex for
the enveloping action. The representing kernel is the contravariant
duality equivalence itself, so its endomorphisms are the natural
endomorphisms of the identity. No semisimplicity hypothesis is used.
-/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild

open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom Opposite
open scoped MonoidalLeftAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
universe v l
variable (k : Type l) [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
  [Abelian C] [Abelian D] [Abelian E] [Linear k C] [Linear k D] [Linear k E]
  [MonoidalCategory C] [MonoidalCategory E] [MonoidalPreadditive C] [MonoidalLinear k C]
  [MonoidalLeftAction E C] [(actionRight E (𝟙_ C)).Additive] [(actionRight E (𝟙_ C)).Linear k]
  {A : E} (h : ModuleInternalHom E (𝟙_ C) (𝟙_ C) A)

/-- Degree zero of (7.82) is the defining internal end adjunction at the unit. -/
def degreeZero : (power (endAlgebra h) 0 ⟶ A) ≃ₗ[k] (𝟙_ C ⟶ 𝟙_ C) :=
  actingHomLinearEquiv k h (𝟙_ E) ≪≫ₗ Linear.homCongr k (λₗ[E] (𝟙_ C)) (Iso.refl _)

variable [RigidCategory C] (T : DeligneTensorProduct.{v,max (v+1) l} k C D E)
  (e : D ≌ C) (o : T.tensor.obj ⋙ actionRight E (𝟙_ C) ≅ (𝟭 C).prod e.functor ⋙ tensor C)

/-- The defining Hom pairing for the canonical algebra on an exterior pair. -/
def uncurry (X : C) (Y : D) :
    (T.tensor.obj.obj (X,Y) ⟶ A) ≃ₗ[k] (X ⊗ e.functor.obj Y ⟶ 𝟙_ C) :=
  actingHomLinearEquiv k h _ ≪≫ₗ Linear.homCongr k (o.app (X,Y)) (Iso.refl _)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] in
theorem uncurry_natural {X X' : C} {Y Y' : D} (a : X' ⟶ X) (b : Y' ⟶ Y)
    (p : T.tensor.obj.obj (X,Y) ⟶ A) :
    uncurry k h T e o X' Y' (T.tensor.obj.map (a ×ₘ b) ≫ p) =
      (a ⊗ₘ e.functor.map b) ≫ uncurry k h T e o X Y p := by
  have eq : (a ⊗ₘ e.functor.map b) ≫ o.inv.app (X,Y) =
    o.inv.app (X',Y') ≫ T.tensor.obj.map (a ×ₘ b) ⊵ₗ (𝟙_ C) := o.inv.naturality (a ×ₘ b)
  have hh {B : E} (f : B ⟶ A) : actingHomLinearEquiv k h B f = h.homEquiv f := (h.homEquiv_eq f).symm
  simp only [uncurry,LinearEquiv.trans_apply,Linear.homCongr_apply,Iso.refl_hom,Category.comp_id,
    hh,h.homEquiv_comp]
  change (o.inv.app (X',Y')) ≫ T.tensor.obj.map (a ×ₘ b) ⊵ₗ (𝟙_ C) ≫ h.homEquiv p =
    (a ⊗ₘ e.functor.map b) ≫ o.inv.app (X,Y) ≫ h.homEquiv p
  simp only [← Category.assoc,eq]

omit [Abelian C] [MonoidalPreadditive C] in
private theorem curry_mate {X Y Y' : C} (b : Y' ⟶ Y) (p : X ⊗ Y ⟶ 𝟙_ C) :
    tensorRightHomEquiv X Y' (Y'ᘁ : C) _ (X ◁ b ≫ p) =
      tensorRightHomEquiv X Y (Yᘁ : C) _ p ≫ (𝟙_ C) ◁ (bᘁ) := by
  simp only [tensorRightHomEquiv, Equiv.coe_fn_mk, comp_whiskerRight, Category.assoc]
  rw [← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    ← coevaluation_comp_rightAdjointMate, whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_right_assoc, whisker_exchange]

/-- The contravariant functor represented by the internal end of the unit. -/
abbrev dualKernel (e : D ≌ C) : Dᵒᵖ ≌ C :=
  e.op.trans (rightDualEquivalence C).leftOp

/-- The regular-action algebra represents right duality on exterior products. -/
def algebraKernel : T.HomKernel A (dualKernel e).functor where
  equiv X Y := uncurry k h T e o X Y ≪≫ₗ tensorRightHomLinearEquiv k X (e.functor.obj Y) ((e.functor.obj Y)ᘁ : C) (𝟙_ C) ≪≫ₗ
    Linear.homCongr k (Iso.refl X) (λ_ _)
  natural {X X' Y Y'} a b p := by
    simp only [LinearEquiv.trans_apply,Linear.homCongr_apply,Iso.refl_inv,Category.id_comp]
    rw [uncurry_natural]
    let z := uncurry k h T e o X Y p
    let d := e.functor.map b
    change tensorRightHomEquiv X' (e.functor.obj Y') ((e.functor.obj Y')ᘁ : C) _ ((a ⊗ₘ d) ≫ z) ≫ (λ_ _).hom =
      a ≫ (tensorRightHomEquiv X (e.functor.obj Y) ((e.functor.obj Y)ᘁ : C) _ z ≫ (λ_ _).hom) ≫ (dᘁ)
    rw [MonoidalCategory.tensorHom_def,Category.assoc]
    have el (q : X ⊗ e.functor.obj Y' ⟶ 𝟙_ C) :
        tensorRightHomEquiv X' (e.functor.obj Y') ((e.functor.obj Y')ᘁ : C) _ (a ▷ _ ≫ q) =
          a ≫ tensorRightHomEquiv X (e.functor.obj Y') ((e.functor.obj Y')ᘁ : C) _ q := by
      apply (tensorRightHomEquiv X' (e.functor.obj Y') ((e.functor.obj Y')ᘁ : C) (𝟙_ C)).symm.injective
      rw [Equiv.symm_apply_apply,tensorRightHomEquiv_symm_naturality,Equiv.symm_apply_apply]
    rw [el,curry_mate]
    simp [d,Category.assoc]

/-- Precomposing with an equivalence preserves and reflects natural endomorphisms. -/
def whiskerEquiv {P Q : Type*} [Category* P] [Category* Q] [Preadditive Q] [Linear k Q]
    (V : P ≌ Q) : (𝟭 Q ⟶ 𝟭 Q) ≃ₗ[k] (V.functor ⟶ V.functor) :=
  LinearEquiv.ofBijective
    { toFun := fun a => Functor.whiskerLeft V.functor a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ((V.congrLeft (E := Q)).fullyFaithfulInverse.map_bijective (𝟭 Q) (𝟭 Q))

/-- Degree one of (7.82). The right unitor removes the trailing unit in the
chosen tensor-power convention. -/
def degreeOne : (power (endAlgebra h) 1 ⟶ A) ≃ₗ[k] (𝟭 C ⟶ 𝟭 C) :=
  Linear.homCongr k (ρ_ A) (Iso.refl _) ≪≫ₗ
    (algebraKernel k h T e o).homEquiv (algebraKernel k h T e o) ≪≫ₗ
    (whiskerEquiv k (dualKernel e)).symm

end CatLib.InternalHochschild
