/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:47:09 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.PairingElements
public import CatLib.TensorCategory.Reconstruction.Quasi.Counit
public import CatLib.TensorCategory.Reconstruction.Quasi.PentagonFactors
public import CatLib.HopfAlgebra.Quantum.QuasiHopf

/-! # The two antipode identities (EGNO (5.27))

To test the first identity, apply the evaluation of the chosen exact pairing.
Move the transpose of a natural endomorphism across this evaluation. The
result is the action of the coproduct on the transported cap, which reduces
to the counit by naturality. The proof using the cup is dual.
-/

@[expose] public section
namespace CatLib.FiberEnd

open CategoryTheory MonoidalCategory QuasiBialgebra
open scoped MonoidalCategory.ExternalProduct TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] (F : C ⥤ ModuleCat.{w} k) (J : QuasiFiberStructure k F)

section Coproduct
variable [FiniteAbelianCategory k C]

variable [RightRigidCategory C]

/-- Naturality at the cap makes it equivariant for the counit action. -/
theorem quasiComul_evaluation (X : C) (a : End F) :
    (externalEndAlgHom k F F (quasiComul k F J a)).asHom.app (Xᘁ, X) ≫
      quasiEvaluation k F J X = quasiCounit k F J a • quasiEvaluation k F J X := by
  have h : a.asHom.app (𝟙_ C) = quasiCounit k F J a • 𝟙 _ :=
    ModuleCat.hom_ext (LinearMap.ext (quasi_app_unit k F J a))
  rw [quasiComul_pair, quasiEvaluation, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, ← a.asHom.naturality_assoc, h, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Linear.comp_smul]

/-- Naturality at the cup makes it equivariant for the counit action. -/
theorem quasiCoevaluation_comul (X : C) (a : End F) :
    quasiCoevaluation k F J X ≫
      (externalEndAlgHom k F F (quasiComul k F J a)).asHom.app (X, Xᘁ) =
    quasiCounit k F J a • quasiCoevaluation k F J X := by
  have h : a.asHom.app (𝟙_ C) = quasiCounit k F J a • 𝟙 _ :=
    ModuleCat.hom_ext (LinearMap.ext (quasi_app_unit k F J a))
  rw [quasiComul_pair, quasiCoevaluation, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, a.asHom.naturality_assoc, h, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul]

end Coproduct

variable [RightRigidCategory C]
    (p : ∀ X : C, ExactPairing (F.obj X) (F.obj (Xᘁ)))
    (hp : ∀ {X Y : C} (f : X ⟶ Y), F.map (fᘁ) ▷ F.obj X ≫ (p X).evaluation' =
      F.obj (Yᘁ) ◁ F.map f ≫ (p Y).evaluation')
    (S : End F →ₐ[k] (End F)ᵐᵒᵖ)
    (hS : ∀ (a : End F) (X : C), F.obj (Xᘁ) ◁ (MulOpposite.unop (S a)).asHom.app X ≫
      (p X).evaluation' = a.asHom.app (Xᘁ) ▷ F.obj X ≫ (p X).evaluation')

local notation "A" => quasiAlpha k F J p hp
local notation "B" => quasiBeta k F J p hp

include hS

/-- Contracting `a ⊗ b` as `S(a) α b` is the action on the transported evaluation. -/
theorem quasi_contract_evaluation (X : C) (t : End F ⊗[k] End F) :
    F.obj (Xᘁ) ◁ (contract (unopAntipode S) (LinearMap.mulLeft k A) t).asHom.app X ≫
      (p X).evaluation' =
    (externalEndAlgHom k F F t).asHom.app (Xᘁ, X) ≫ quasiEvaluation k F J X := by
  induction t using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | tmul a b =>
    rw [contract_tmul, externalEndAlgHom_tmul_app]
    change F.obj (Xᘁ) ◁ (b.asHom.app X ≫ (A).asHom.app X ≫
      (MulOpposite.unop (S a)).asHom.app X) ≫ _ = _
    rw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc, hS,
      whisker_exchange_assoc (a.asHom.app (Xᘁ)) ((A).asHom.app X), quasiAlpha_evaluation,
      tensorHom_def'_assoc]

/-- Contracting `a ⊗ b` as `a β S(b)` is the action on the transported coevaluation. -/
theorem quasi_coevaluation_contract (X : C) (t : End F ⊗[k] End F) :
    (p X).coevaluation' ≫ (contract (LinearMap.mulRight k B) (unopAntipode S) t).asHom.app X ▷
      F.obj (Xᘁ) = quasiCoevaluation k F J X ≫ (externalEndAlgHom k F F t).asHom.app (X, Xᘁ) := by
  induction t using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | tmul a b =>
    rw [contract_tmul, externalEndAlgHom_tmul_app]
    change _ ≫ ((MulOpposite.unop (S b)).asHom.app X ≫ (B).asHom.app X ≫
      a.asHom.app X) ▷ F.obj (Xᘁ) = _
    rw [comp_whiskerRight, comp_whiskerRight, ← Category.assoc,
      quasiS_coevaluation k F p S hS, Category.assoc, whisker_exchange_assoc,
      ← Category.assoc, quasiBeta_coevaluation, tensorHom_def']

variable [FiniteAbelianCategory k C]

/-- The first equation of (5.27), `∑ S(a₁) α a₂ = ε(a) α`. -/
theorem quasi_eval_identity (a : End F) :
    contract (unopAntipode S) (LinearMap.mulLeft k A) (quasiComul k F J a) =
      quasiCounit k F J a • A := by
  refine End.ext (NatTrans.ext (funext fun X => ?_))
  apply eq_of_evaluation (p X)
  rw [quasi_contract_evaluation k F J p hp S hS, quasiComul_evaluation]
  change _ = F.obj (Xᘁ) ◁ (quasiCounit k F J a • (A).asHom.app X) ≫ (p X).evaluation'
  rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, quasiAlpha_evaluation]

/-- The second equation of (5.27), `∑ a₁ β S(a₂) = ε(a) β`. -/
theorem quasi_coeval_identity (a : End F) :
    contract (LinearMap.mulRight k B) (unopAntipode S) (quasiComul k F J a) =
      quasiCounit k F J a • B := by
  refine End.ext (NatTrans.ext (funext fun X => ?_))
  apply eq_of_coevaluation (p X)
  rw [quasi_coevaluation_contract k F J p hp S hS, quasiCoevaluation_comul]
  change _ = (p X).coevaluation' ≫ (quasiCounit k F J a • (B).asHom.app X) ▷ F.obj (Xᘁ)
  rw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, quasiBeta_coevaluation]

end CatLib.FiberEnd
