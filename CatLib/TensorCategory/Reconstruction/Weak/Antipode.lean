/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:10:43 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.HopfAlgebra
public import CatLib.TensorCategory.Reconstruction.Weak.CounitalMaps
public import Mathlib.RingTheory.Coalgebra.Convolution

/-! # The antipode for a separable Frobenius fiber functor

Use EGNO’s transposition from (5.3) with the pairing carried by the
Frobenius functor. The coproduct acts on a cup or cap by the component
at the unit, which now gives a counital map. See McCurdy,
*Graphical Methods for Tannaka Duality*, §4.2.1, Theorem 2, Figs. 3–6.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd.Weak
open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct MonoidalCategory.ExternalProduct

set_option backward.isDefEq.respectTransparency false
universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{w} k) [F.LaxMonoidal] [F.OplaxMonoidal]
    [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [∀ X, FiniteDimensional k (F.obj X)]

attribute [local instance] coalgebra

variable [IsSeparableFrobenius F] [RightRigidCategory C]
local notation "S" => FiberEnd.antipode k F
local notation "m" => LinearMap.mul' k (End F)
local notation "tgt" => WeakBialgebra.target k (End F)
local notation "src" => WeakBialgebra.source k (End F)

/-- EGNO (7.86). Test the convolution product against coevaluation. -/
theorem id_mul_antipode (a : End F) :
    (m) ((S).lTensor (End F) (comul k F a)) = (tgt) a := by
  refine End.ext (NatTrans.ext (funext fun X => ?_))
  apply eq_of_coevaluation (mapExactPairing F X (Xᘁ))
  rw [coevaluation_mul_antipode, comul_external, external_app, target_app]
  change (ε F ≫ F.map (η_ X (Xᘁ)) ≫ δ F _ _) ≫ μ F _ _ ≫ _ ≫ δ F _ _ =
    (ε F ≫ F.map (η_ X (Xᘁ)) ≫ δ F _ _) ≫ _
  simp only [Category.assoc, IsSeparableFrobenius.separable_assoc, a.asHom.naturality_assoc,
    split_leftAction, leftAction_natural_assoc, leftAction_unit_assoc]

/-- EGNO (7.87). Test the convolution product against evaluation. -/
theorem antipode_mul_id (a : End F) :
    (m) ((S).rTensor (End F) (comul k F a)) = (src) a := by
  refine End.ext (NatTrans.ext (funext fun X => ?_))
  apply eq_of_evaluation (mapExactPairing F X (Xᘁ))
  rw [mul_antipode_evaluation, comul_external, external_app, source_app]
  change (μ F _ _ ≫ _ ≫ δ F _ _) ≫ μ F _ _ ≫ F.map (ε_ X (Xᘁ)) ≫ η F =
    _ ≫ μ F _ _ ≫ F.map (ε_ X (Xᘁ)) ≫ η F
  simp only [Category.assoc, IsSeparableFrobenius.separable_assoc, ← a.asHom.naturality_assoc,
    rightCoaction_merge_assoc, rightCoaction_natural_assoc, rightCoaction_counit]

omit [RightRigidCategory C] in
/-- Contracting the right unit leg after the split coproduct recovers
the original endomorphism, by separability. -/
theorem right_action_comul (a : End F) (Y : C) :
    (ρ_ (F.obj Y)).inv ≫ F.obj Y ◁ ε F ≫
      (externalEndAlgEquiv k F F (comul k F a)).asHom.app (Y, 𝟙_ C) ≫
      μ F Y (𝟙_ C) ≫ F.map (ρ_ Y).hom = a.asHom.app Y := by
  rw [comul_external, external_app]
  simp only [Category.assoc, IsSeparableFrobenius.separable_assoc,
    Functor.LaxMonoidal.right_unitality_inv_assoc, a.asHom.naturality_assoc,
    ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id]

/-- Balance moves the target action to the dual side of the evaluation. -/
theorem antipode_target_evaluation (X : C) (z : End F ⊗[k] End F) :
    F.obj (Xᘁ) ◁ ((m) (TensorProduct.map (S) (tgt) z)).asHom.app X ≫
      (mapExactPairing F X (Xᘁ)).evaluation' =
    ((ρ_ (F.obj (Xᘁ))).inv ≫ F.obj (Xᘁ) ◁ ε F ≫
      (externalEndAlgEquiv k F F z).asHom.app (Xᘁ, 𝟙_ C) ≫
      μ F (Xᘁ) (𝟙_ C) ≫ F.map (ρ_ (Xᘁ)).hom) ▷ F.obj X ≫
      (mapExactPairing F X (Xᘁ)).evaluation' := by
  induction z using TensorProduct.inductionOn with
  | add _ _ ha hb => simp [ha, hb]
  | tmul a b =>
    rw [TensorProduct.map_tmul, LinearMap.mul'_apply, externalEndAlgEquiv_tmul_app]
    change F.obj (Xᘁ) ◁ (((tgt) b).asHom.app X ≫ ((S) a).asHom.app X) ≫ _ = _
    rw [whiskerLeft_comp, Category.assoc, antipode_evaluation, whisker_exchange_assoc, target_app]
    change _ ≫ _ ≫ μ F _ _ ≫ F.map (ε_ X (Xᘁ)) ≫ η F =
      _ ≫ μ F _ _ ≫ F.map (ε_ X (Xᘁ)) ≫ η F
    rw [balance_assoc, tensorHom_def, Category.assoc (a.asHom.app (Xᘁ) ▷ F.obj (𝟙_ C)),
      whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]
    simp only [rightAction, whiskerLeft_comp, comp_whiskerRight, Category.assoc]

/-- EGNO (7.88). Associativity identifies S ⋆ id ⋆ S with S ⋆ εₜ. -/
theorem antipode_mul_id_mul_antipode (a : End F) :
    (S) a = (m) (TensorProduct.map ((m) ∘ₗ (S).rTensor (End F)) (S)
      ((comul k F).rTensor (End F) (comul k F a))) := by
  let s := WithConv.toConv (S)
  let i := WithConv.toConv (LinearMap.id (M := End F) (R := k))
  have h : i * s = WithConv.toConv (tgt) := by
    apply WithConv.ofConv_injective
    exact LinearMap.ext (id_mul_antipode k F)
  rw [LinearMap.map_rTensor]
  change (S) a = (s * i * s).ofConv a
  rw [mul_assoc, h]
  refine End.ext (NatTrans.ext (funext fun X => ?_))
  apply eq_of_evaluation (mapExactPairing F X (Xᘁ))
  rw [antipode_evaluation]
  have e := antipode_target_evaluation k F X (comul k F a)
  rw [right_action_comul] at e
  exact e.symm

/-- The weak antipode in EGNO 7.23.11. Only EGNO left duals are required. -/
theorem isWeakAntipode : IsWeakAntipode k (End F) (S) :=
  ⟨id_mul_antipode k F, antipode_mul_id k F, antipode_mul_id_mul_antipode k F⟩

end CatLib.FiberEnd.Weak
