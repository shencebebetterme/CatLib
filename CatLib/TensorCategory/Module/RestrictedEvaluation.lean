/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:22:54 +08:00
-/
module

public import CatLib.TensorCategory.Module.RestrictedPairing
public import CatLib.TensorCategory.Module.RelativeDeligneEvaluation
public import CatLib.TensorCategory.Module.InternalHomDuality

/-! # Relative tensoring by a homogeneous subcategory

If `Yᘁ ⊗ X` belongs to the balancing category for all `X,Y` in the
first input, adjunction computes maps between pure products using only
internal Homs in the second input.
-/

@[expose] public section
noncomputable section
namespace CatLib.SubcategoryAction
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] left
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]
    (D L : ObjectProperty C) [D.IsMonoidal] [RestrictedTensor.RightStable D L]
    (N P : ObjectProperty M)
attribute [local instance] submodule
variable [Stable D N] [Stable D P] (act : ∀ {X n}, L X → N n → P (X ⊙ₗ n))
variable [RightRigidCategory C]
open ModuleInternalHom

/-- The adjoint of a contraction acts by the transposed first leg. -/
theorem transpose_contract {X Y A : C} {n q : M} (f : X ⟶ Y ⊗ A) (g : A ⊙ₗ n ⟶ q) :
    (αₗ (Yᘁ : C) X n).hom ≫ ((actionDualAdjunction M Y (Yᘁ)).homEquiv _ _).symm
      ((f ⊙ₗₘ 𝟙 n) ≫ (αₗ Y A n).hom ≫ (𝟙 Y ⊙ₗₘ g)) =
    (tensorLeftHomEquiv X Y (Yᘁ) A).symm f ⊵ₗ n ≫ g := by
  erw [actionHom_id, id_actionHom, ← Category.assoc (f ⊵ₗ n),
    (actionDualAdjunction M Y (Yᘁ)).homEquiv_naturality_right_symm
      (f ⊵ₗ n ≫ (αₗ Y A n).hom) g]
  rw [Adjunction.homEquiv_counit]
  simp [actionDualAdjunction, -actionHomLeft_action, actionIso_inv, -inv_actionHomLeft,
    actionAssociator_hom, tensorLeftHomEquiv, whiskerRight_actionHomLeft, Category.assoc]

local notation "B" => pairing D L N P act

def carrierHom {E : Type*} [Category* E] (Q : ObjectProperty E) (a b : Q.FullSubcategory) :
    (a ⟶ b) ≃ (a.obj ⟶ b.obj) where
  toFun f := f.hom
  invFun f := Q.homMk f
  left_inv _ := rfl
  right_inv _ := rfl

/-- Tensor duality and the representing property give the contraction formula. -/
def pairEvaluations (dual : ∀ Y X : L.FullSubcategory, D ((Y.objᘁ : C) ⊗ X.obj))
    {H : N.FullSubcategory → N.FullSubcategory → D.FullSubcategory}
    (w : ∀ n q, ModuleInternalHom D.FullSubcategory n q (H n q)) : (B).Evaluations where
  hom := H
  ev n q := (w n q).eval
  factors := by
    intro n q x g
    obtain ⟨a, ha⟩ := (w n q).homEquiv.surjective g
    rw [(w n q).homEquiv_eq] at ha
    exact ⟨a, ha⟩
  bijective X Y n q := by
    let d : D.FullSubcategory := ⟨_, dual Y X⟩
    let e := (carrierHom L X (Y ⊙ᵣ H n q)).trans
      ((tensorLeftHomEquiv X.obj Y.obj (Y.objᘁ) (H n q).obj).symm.trans
        ((carrierHom D d (H n q)).symm.trans ((actingHomEquiv (w n q) d).trans
          (carrierHom N (d ⊙ₗ n) q))))
    let t := (carrierHom P ((B).toFunctor.obj (X,n)) ((B).toFunctor.obj (Y,q))).trans
      (((actionDualAdjunction M Y.obj (Y.objᘁ)).homEquiv (X.obj ⊙ₗ n.obj) q.obj).symm.trans
        ((αₗ (Y.objᘁ : C) X.obj n.obj).symm.homCongr (Iso.refl q.obj)))
    have eq : (fun f : X ⟶ Y ⊙ᵣ H n q => (B).contract (H n q) f (w n q).eval) = ⇑(e.trans t.symm) := by
      funext f
      apply t.injective
      erw [Equiv.trans_apply e t.symm, t.apply_symm_apply]
      let a : d ⟶ H n q := D.homMk ((tensorLeftHomEquiv X.obj Y.obj (Y.objᘁ) (H n q).obj).symm f.hom)
      change (αₗ (Y.objᘁ : C) X.obj n.obj).hom ≫
        ((actionDualAdjunction M Y.obj (Y.objᘁ)).homEquiv _ _).symm
          ((f.hom ⊙ₗₘ 𝟙 n.obj) ≫ (αₗ Y.obj (H n q).obj n.obj).hom ≫ (𝟙 Y.obj ⊙ₗₘ (w n q).eval.hom)) ≫
          𝟙 q.obj = ((w n q).homEquiv a : d ⊙ₗ n ⟶ q).hom
      rw [Category.comp_id, transpose_contract, (w n q).homEquiv_eq]
      rfl
    exact eq.symm ▸ (e.trans t.symm).bijective

end CatLib.SubcategoryAction
