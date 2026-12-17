/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:33:12 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Antipode
public import CatLib.TensorCategory.Reconstruction.Bialgebra
public import Mathlib.RingTheory.HopfAlgebra.Basic

/-! # The antipode axiom (EGNO 5.3.1)

Test the two convolution products against the transported coevaluation and
evaluation. Transposition turns each test into the action of an external
endomorphism on two fibers, as in (5.3). For a coproduct, naturality at the
cup or cap reduces this to the scalar action on the unit, as in (5.4).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalCategory.ExternalProduct TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{w} k)

section Frobenius

variable [F.LaxMonoidal] [F.OplaxMonoidal] [IsSeparableFrobenius F]
    [Abelian C] [Linear k C] [FiniteAbelianCategory k C] [RightRigidCategory C]
    [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [∀ X, FiniteDimensional k (F.obj X)]

/-- EGNO (5.3), tested by precomposing with the cup. For a pure tensor `a ⊗ b`,
transpose the action of `b` across the cup to obtain `a S(b)`. -/
theorem coevaluation_mul_antipode (X : C) (t : End F ⊗[k] End F) :
    (mapExactPairing F X (Xᘁ)).coevaluation' ≫
      (LinearMap.mul' k (End F) ((antipode k F).lTensor (End F) t)).asHom.app X ▷ F.obj (Xᘁ) =
    (mapExactPairing F X (Xᘁ)).coevaluation' ≫
      (externalEndAlgEquiv k F F t).asHom.app (X, Xᘁ) := by
  induction t using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | tmul a b =>
    rw [LinearMap.lTensor_tmul, LinearMap.mul'_apply, externalEndAlgEquiv_tmul_app]
    change _ ≫ ((antipode k F b).asHom.app X ≫ a.asHom.app X) ▷ F.obj (Xᘁ) = _
    rw [comp_whiskerRight, ← Category.assoc, antipode_coevaluation, Category.assoc,
      ← tensorHom_def']

/-- The companion calculation against the cap. It moves `a` to the other side
of the evaluation pairing, giving `S(a) b`. -/
theorem mul_antipode_evaluation (X : C) (t : End F ⊗[k] End F) :
    F.obj (Xᘁ) ◁
      (LinearMap.mul' k (End F) ((antipode k F).rTensor (End F) t)).asHom.app X ≫
        (mapExactPairing F X (Xᘁ)).evaluation' =
    (externalEndAlgEquiv k F F t).asHom.app (Xᘁ, X) ≫
      (mapExactPairing F X (Xᘁ)).evaluation' := by
  induction t using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | tmul a b =>
    rw [LinearMap.rTensor_tmul, LinearMap.mul'_apply, externalEndAlgEquiv_tmul_app]
    change F.obj (Xᘁ) ◁ (b.asHom.app X ≫ (antipode k F a).asHom.app X) ≫ _ = _
    rw [whiskerLeft_comp, Category.assoc, antipode_evaluation, ← Category.assoc,
      ← tensorHom_def']

end Frobenius

variable [F.Monoidal]

private theorem app_unit_eq_smul (a : End F) :
    a.asHom.app (𝟙_ C) = counit k F a • 𝟙 _ :=
  ModuleCat.hom_ext (LinearMap.ext (app_unit k F a))

variable [Abelian C] [Linear k C] [FiniteAbelianCategory k C] [RightRigidCategory C]

section LeftExact
variable [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [∀ X, FiniteDimensional k (F.obj X)]

/-- EGNO (5.4). The action of the coproduct on a coevaluation is multiplication
by the counit. -/
theorem coevaluation_comul (X : C) (a : End F) :
    (mapExactPairing F X (Xᘁ)).coevaluation' ≫
      (externalEndAlgEquiv k F F (comul k F a)).asHom.app (X, Xᘁ) =
    counit k F a • (mapExactPairing F X (Xᘁ)).coevaluation' := by
  rw [comul_app]
  change (ε F ≫ F.map (η_ X (Xᘁ)) ≫ δ F _ _) ≫ μ F _ _ ≫ _ ≫ δ F _ _ =
    _ • (ε F ≫ F.map (η_ X (Xᘁ)) ≫ δ F _ _)
  rw [Category.assoc, Category.assoc, Functor.Monoidal.δ_μ_assoc, a.asHom.naturality_assoc,
    app_unit_eq_smul, Linear.smul_comp, Category.id_comp, Linear.comp_smul]

/-- Naturality at evaluation gives the scalar action on the other side. -/
theorem comul_evaluation (X : C) (a : End F) :
    (externalEndAlgEquiv k F F (comul k F a)).asHom.app (Xᘁ, X) ≫
      (mapExactPairing F X (Xᘁ)).evaluation' =
    counit k F a • (mapExactPairing F X (Xᘁ)).evaluation' := by
  rw [comul_app]
  change (μ F _ _ ≫ _ ≫ δ F _ _) ≫ μ F _ _ ≫ F.map (ε_ X (Xᘁ)) ≫ η F =
    _ • (μ F _ _ ≫ F.map (ε_ X (Xᘁ)) ≫ η F)
  rw [Category.assoc, Category.assoc, Functor.Monoidal.δ_μ_assoc, ← a.asHom.naturality_assoc,
    app_unit_eq_smul, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Linear.comp_smul]

/-- EGNO (5.2), `μ (id ⊗ S) Δ = i ε`. -/
theorem mul_antipode_lTensor_comul :
    LinearMap.mul' k (End F) ∘ₗ (antipode k F).lTensor (End F) ∘ₗ (comul k F).toLinearMap =
      Algebra.linearMap k (End F) ∘ₗ (counit k F).toLinearMap := by
  refine LinearMap.ext fun a => End.ext (NatTrans.ext (funext fun X => ?_))
  apply eq_of_coevaluation (mapExactPairing F X (Xᘁ))
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Algebra.linearMap_apply,
    Algebra.algebraMap_eq_smul_one, coevaluation_mul_antipode, coevaluation_comul]
  change _ = _ ≫ (counit k F a • 𝟙 (F.obj X)) ▷ F.obj (Xᘁ)
  simp

/-- EGNO (5.2), `μ (S ⊗ id) Δ = i ε`. -/
theorem mul_antipode_rTensor_comul :
    LinearMap.mul' k (End F) ∘ₗ (antipode k F).rTensor (End F) ∘ₗ (comul k F).toLinearMap =
      Algebra.linearMap k (End F) ∘ₗ (counit k F).toLinearMap := by
  refine LinearMap.ext fun a => End.ext (NatTrans.ext (funext fun X => ?_))
  apply eq_of_evaluation (mapExactPairing F X (Xᘁ))
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Algebra.linearMap_apply,
    Algebra.algebraMap_eq_smul_one, mul_antipode_evaluation, comul_evaluation]
  change _ = F.obj (Xᘁ) ◁ (counit k F a • 𝟙 (F.obj X)) ≫ _
  simp

/-- The reconstructed Hopf algebra. EGNO 5.3.1 needs only one-sided duals. -/
@[instance_reducible] def hopfAlgebra : HopfAlgebra k (End F) where
  toBialgebra := bialgebra k F
  antipode := antipode k F
  mul_antipode_lTensor_comul := mul_antipode_lTensor_comul k F
  mul_antipode_rTensor_comul := mul_antipode_rTensor_comul k F

end LeftExact

/-- The Hopf algebra of a fiber functor on a finite monoidal category with
EGNO left duals. -/
@[instance_reducible] def hopfOfFiberFunctor (h : IsFiberFunctor k F) : HopfAlgebra k (End F) := by
  let := h.linear
  let := h.preservesFiniteLimits
  let := h.finite
  let := F.additive_of_preserves_binary_products
  exact hopfAlgebra k F

end CatLib.FiberEnd
