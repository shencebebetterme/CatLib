/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 11:58:24 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeDeligneRegular
public import CatLib.TensorCategory.Module.RelativeDeligneFunctor
public import CatLib.TensorCategory.Module.BalancedComposition
public import CatLib.TensorCategory.Module.InternalHomModuleFunctor

/-! # Evaluation as a balanced transformation -/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory MonoidalCategory Limits ModuleInternalHom
open scoped MonoidalRightAction MonoidalLeftAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
variable {C M N P : Type*} [Category* C] [Category* M] [Category* N] [Category* P]
    [MonoidalCategory C] [MonoidalRightAction C M] [MonoidalLeftAction C N]
    [RightRigidCategory C] (R : BalancedBifunctor C M N P)
    {m : N} {H : N → C} (t : ∀ n, ModuleInternalHom C m n (H n))

/-- Send a pair (x,n) to x · [m,n]. -/
def homPair : BalancedBifunctor C M N M :=
  (regularTensor C M).pullLeft (moduleFunctor t)

abbrev atObject (n : N) := Prod.sectL M n ⋙ R.toFunctor

def evaluationMap (x : M) (n : N) :
    R.toFunctor.obj (x ⊙ᵣ H n,m) ⟶ R.toFunctor.obj (x,n) :=
  (R.balance x (H n) m).hom ≫ R.toFunctor.map (𝟙 x ×ₘ (t n).eval)

omit [RightRigidCategory C] in
theorem evaluationMap_natural {x y : M} {n p : N} (f : x ⟶ y) (g : n ⟶ p) :
    R.toFunctor.map ((f ⊙ᵣₘ (functor t).map g) ×ₘ 𝟙 m) ≫ R.evaluationMap t y p =
      R.evaluationMap t x n ≫ R.toFunctor.map (f ×ₘ g) := by
  unfold evaluationMap
  rw [reassoc_of% R.naturality f (show H n ⟶ H p from (functor t).map g) (𝟙 m),Category.assoc,
    ← R.toFunctor.map_comp,← R.toFunctor.map_comp]
  simp [functor_map_eval]

theorem evaluationMap_balance (x : M) (a : C) (n : N) :
    R.toFunctor.map (((αᵣ x a (H n)).inv ≫ x ⊴ᵣ (lineator t a n).hom) ×ₘ 𝟙 m) ≫
      R.evaluationMap t x (a ⊙ₗ n) =
    R.evaluationMap t (x ⊙ᵣ a) n ≫ (R.balance x a n).hom := by
  have e := R.contract_dinatural (lineator t a n).hom (αᵣ x a (H n)).inv (t _).eval
  rw [lineator_eval] at e
  unfold contract at e
  unfold evaluationMap
  rw [e,Category.assoc,R.balance_second, R.balance_tensor_assoc]
  simp [← R.toFunctor.map_comp]

/-- Balanced evaluation on a pair descends to the relative product. -/
def evaluation : (homPair (M := M) t).postcompose (R.atObject m) ⟶ R where
  hom := {
    app := fun x => R.evaluationMap t x.1 x.2
    naturality := fun _ _ f => R.evaluationMap_natural t f.1 f.2 }
  comm x a n := by
    change R.toFunctor.map (((αᵣ x a (H n)).inv ≫ (𝟙 x ⊙ᵣₘ (lineator t a n).hom)) ×ₘ 𝟙 m) ≫
      R.evaluationMap t x (a ⊙ₗ n) = _
    rw [MonoidalRightAction.id_actionHom]
    exact R.evaluationMap_balance t x a n

omit [RightRigidCategory C] in
theorem contraction_identity (x : M) :
    ∃ f : x ⟶ x ⊙ᵣ H m, (R.atObject m).map f ≫ R.evaluationMap t x m =
      𝟙 (R.toFunctor.obj (x,m)) := by
  obtain ⟨a,ha⟩ := (t m).homEquiv.surjective ((λₗ[C] m).hom ≫ 𝟙 m)
  rw [(t m).homEquiv_eq] at ha
  refine ⟨(𝟙 x ≫ (ρᵣ[C] x).inv) ≫ x ⊴ᵣ a,?_⟩
  have h := R.contract_dinatural a (𝟙 x ≫ (ρᵣ[C] x).inv) (t m).eval
  rw [show (a ⊵ₗ m) ≫ (t m).eval = _ from ha,R.contract_unit] at h
  exact h.trans (R.toFunctor.map_id (x,m))

end CatLib.BalancedBifunctor
