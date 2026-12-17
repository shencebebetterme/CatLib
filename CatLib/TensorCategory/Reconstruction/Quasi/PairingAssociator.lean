/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:51:45 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.PairingContractions
public import CatLib.TensorCategory.Reconstruction.Quasi.PairingIdentities
public import CatLib.TensorCategory.Reconstruction.Quasi.PairingTriangles
public import CatLib.TensorCategory.Reconstruction.Quasi.Associator

/-! # The two contractions of the reconstructed associator (EGNO (5.28))

The action of any cubic tensor can be inserted in either duality triangle.
On decomposable tensors, sliding an endomorphism across the pairing introduces
the antipode. Linearity and (5.20) then identify the required contractions.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd

open CategoryTheory MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] [RightRigidCategory C]
    (F : C ⥤ ModuleCat.{w} k) (J : QuasiFiberStructure k F)
open QuasiBialgebra
open scoped MonoidalCategory.ExternalProduct

variable (p : ∀ X : C, ExactPairing (F.obj X) (F.obj (Xᘁ)))
    (hp : ∀ {X Y : C} (f : X ⟶ Y), F.map (fᘁ) ▷ F.obj X ≫ (p X).evaluation' =
      F.obj (Yᘁ) ◁ F.map f ≫ (p Y).evaluation')
    (S : End F →ₐ[k] (End F)ᵐᵒᵖ)
    (hS : ∀ (a : End F) (X : C), F.obj (Xᘁ) ◁ (MulOpposite.unop (S a)).asHom.app X ≫
      (p X).evaluation' = a.asHom.app (Xᘁ) ▷ F.obj X ≫ (p X).evaluation')

local notation "A" => quasiAlpha k F J p hp
local notation "B" => quasiBeta k F J p hp
local notation "T" => End F ⊗[k] (End F ⊗[k] End F)

include hS

/-- Insert the cubic tensor between the cup and the cap on the first strand. -/
theorem quasi_contract_first (X : C) (t : T) :
    quasiCoevaluation k F J X ▷ F.obj X ≫ (α_ _ _ _).hom ≫
      (tripleEndAlgHom k F t).asHom.app (X, Xᘁ, X) ≫ F.obj X ◁ quasiEvaluation k F J X =
      (λ_ (F.obj X)).hom ≫
        (contractThree (LinearMap.mulRight k B) (unopAntipode S)
          (LinearMap.mulLeft k A) t).asHom.app X ≫ (ρ_ (F.obj X)).inv := by
  induction t using TensorProduct.inductionOn with
  | add _ _ ha hb => simp [ha, hb]
  | tmul a t =>
    induction t using TensorProduct.inductionOn with
    | add _ _ ha hb => simp [TensorProduct.tmul_add, ha, hb]
    | tmul b c =>
      rw [contractThree_tmul, tripleEndAlgHom_tmul_app, ← quasiAlpha_evaluation k F J p hp,
        ← quasiBeta_coevaluation k F J p hp]
      simpa only [LinearMap.mulLeft_apply, LinearMap.mulRight_apply, End.mul_asHom,
        NatTrans.comp_app, Category.assoc] using!
        contractFirst (p X) (a.asHom.app X) (b.asHom.app (Xᘁ)) (c.asHom.app X)
          ((A).asHom.app X) ((B).asHom.app X) _ (hS b X)

/-- Insert the cubic tensor on the opposite strand and test against the cap. -/
theorem quasi_contract_second (X : C) (t : T) :
    ((ρ_ (F.obj (Xᘁ))).inv ≫ F.obj (Xᘁ) ◁ quasiCoevaluation k F J X ≫
      (tripleEndAlgHom k F t).asHom.app (Xᘁ, X, Xᘁ) ≫ (α_ _ _ _).inv ≫
      quasiEvaluation k F J X ▷ F.obj (Xᘁ) ≫ (λ_ (F.obj (Xᘁ))).hom) ▷ F.obj X ≫
      (p X).evaluation' =
    F.obj (Xᘁ) ◁ (contractThree ((LinearMap.mulRight k A).comp (unopAntipode S))
      (LinearMap.mulRight k B) (unopAntipode S) t).asHom.app X ≫ (p X).evaluation' := by
  induction t using TensorProduct.inductionOn with
  | add _ _ ha hb => simpa using congrArg₂ (· + ·) ha hb
  | tmul a t =>
    induction t using TensorProduct.inductionOn with
    | add _ _ ha hb => simpa [TensorProduct.tmul_add] using congrArg₂ (· + ·) ha hb
    | tmul b c =>
      rw [contractThree_tmul, tripleEndAlgHom_tmul_app, ← quasiAlpha_evaluation k F J p hp,
        ← quasiBeta_coevaluation k F J p hp]
      simpa only [LinearMap.comp_apply, LinearMap.mulRight_apply, End.mul_asHom,
        NatTrans.comp_app, Category.assoc] using!
        contractSecond (p X) (a.asHom.app (Xᘁ)) (b.asHom.app X) (c.asHom.app (Xᘁ))
          ((A).asHom.app X) ((B).asHom.app X) _ _ (hS a X) (hS c X)

variable [FiniteAbelianCategory k C] (hJ : J.IsNormalized)
include hJ

/-- The first identity of EGNO (5.28). -/
theorem quasi_triangle :
    contractThree (LinearMap.mulRight k B) (unopAntipode S) (LinearMap.mulLeft k A)
      (quasiAssociator k F J).val = 1 := by
  refine End.ext (NatTrans.ext (funext fun X => ?_))
  have h := quasi_contract_first k F J p hp S hS X (quasiAssociator k F J).val
  rw [quasiAssociator_app, quasiEvaluation_coevaluation k F J hJ] at h
  apply (cancel_epi (λ_ (F.obj X)).hom).mp
  apply (cancel_mono (ρ_ (F.obj X)).inv).mp
  simpa only [Category.assoc, End.one_asHom, NatTrans.id_app, Category.id_comp] using! h.symm

/-- The second identity of EGNO (5.28), with Φ⁻¹ in place of Φ. -/
theorem quasi_triangle_inv :
    contractThree ((LinearMap.mulRight k A).comp (unopAntipode S))
      (LinearMap.mulRight k B) (unopAntipode S) (quasiAssociator k F J).inv = 1 := by
  refine End.ext (NatTrans.ext (funext fun X => ?_))
  apply eq_of_evaluation (p X)
  rw [← quasi_contract_second k F J p hp S hS, quasiAssociator_inv_app,
    reassoc_of% quasiCoevaluation_evaluation k F J hJ X, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id]
  simp

end CatLib.FiberEnd
