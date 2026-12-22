/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:51:45 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Recognition.Evaluation

/-! # Equivariantization for any linear module action -/
@[expose] public section
noncomputable section
namespace CatLib.SchemeAction
open CategoryTheory MonoidalCategory Category Limits
open scoped TensorProduct
open FiniteModuleRep Family
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace Recognition
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  {V W : FiniteModuleRep k H}
local notation "A" => cofree k H
local notation "c" => cofreeCounit k H
open MonoidalLeftAction
open scoped MonoidalLeftAction
attribute [local instance] algebra
variable {D : Type*} [Category* D] [MonoidalLeftAction (FiniteModuleRep k H) D]
  {X Y : D}
local notation "M" => leftActionMonad D (cofree k H)

variable [Abelian D] [Linear k D] [LinearModuleCategory (FiniteModuleRep k H) D k]

def datum (P : (M).Algebra) : Datum k H P.A where
  α V := by
    let : (actionRight (FiniteModuleRep k H) P.A).Additive :=
      Functor.additive_of_preserves_binary_products _
    exact (Linear.rightComp k _ P.a).comp
      (((actionRight (FiniteModuleRep k H) P.A).mapLinearMap k).comp (bindLinear V))
  natural f q := by
    change _ ≫ bind q ⊵ₗ P.A ≫ P.a = bind (q.comp f.hom.hom) ⊵ₗ P.A ≫ P.a
    rw [← bind_comp,comp_actionHomLeft,assoc]
  unit := by
    change bind (unitFunctional k H) ⊵ₗ P.A ≫ P.a = _
    have e := P.unit
    change ((λₗ[FiniteModuleRep k H] P.A).inv ≫ bind (unitFunctional k H) ⊵ₗ P.A) ≫ P.a = _ at e
    rw [assoc] at e
    rw [← cancel_epi (λₗ[FiniteModuleRep k H] P.A).inv,e,Iso.inv_hom_id]
  mul V W p q := by
    change _ ≫ bind (tensorFunctional p q) ⊵ₗ P.A ≫ P.a =
      V ⊴ₗ (bind q ⊵ₗ P.A ≫ P.a) ≫ bind p ⊵ₗ P.A ≫ P.a
    rw [← assoc,product_eval,assoc,assoc,P.assoc,actionHomRight_comp,assoc,
      action_exchange_assoc (bind p) P.a]
    rfl

theorem datum_cofree (P : (M).Algebra) :
    (datum P).α (A) (c) = P.a := by
  change bind (c) ⊵ₗ P.A ≫ P.a = P.a
  rw [bind_id,id_actionHomLeft,id_comp]

private theorem same {E : Type*} [Category* E] {T : Monad E} {Z : E}
    {r t : T.obj Z ⟶ Z} {j l n m} (h : r = t) :
    (⟨Z,r,j,l⟩ : T.Algebra) = ⟨Z,t,n,m⟩ := by
  subst t
  rfl

def equivalence : (M).Algebra ≃ Σ X : D, Datum k H X where
  toFun P := ⟨P.A,datum P⟩
  invFun e := e.2.model
  left_inv P := by
    obtain ⟨X,r,t,u⟩ := P
    exact same (datum_cofree (⟨X,r,t,u⟩ : (M).Algebra))
  right_inv e := by
    obtain ⟨X,e⟩ := e
    have h : datum e.model = e := by
      apply Datum.ext
      funext V
      exact LinearMap.ext fun p => e.formula p
    exact congrArg (Sigma.mk X) h

theorem intertwines (P Q : (M).Algebra) (f : P.A ⟶ Q.A) :
    (∀ (V : FiniteModuleRep k H) (p : Module.Dual k V.V),
      V ⊴ₗ f ≫ (datum Q).α V p = (datum P).α V p ≫ f) ↔
      (M).map f ≫ Q.a = P.a ≫ f := by
  constructor
  · intro h
    have t := h (A) (c)
    rw [datum_cofree,datum_cofree] at t
    exact t
  · intro h V p
    rw [← (datum P).formula,← (datum Q).formula,datum_cofree,datum_cofree,
      action_exchange_assoc,assoc]
    exact congrArg (bind p ⊵ₗ P.A ≫ ·) h

end Recognition
end CatLib.SchemeAction