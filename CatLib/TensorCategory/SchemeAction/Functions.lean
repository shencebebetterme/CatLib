/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:47:29 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Composition
public import CatLib.TensorCategory.ExactSequence.Centrality.Scheme.Coproduct
public import CatLib.TensorCategory.ExactSequence.Centrality.Scheme.Multiplication

/-! # The coordinate algebra acts on the regular family -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace SchemeAction
open Bimonad.Induced Functor.OplaxMonoidal
variable {k : Type u} [Field k] {D : Type*} [Category* D] [TensorCategory k D]
  (T : Monad D) [IsBimonad T]
local notation "K" => T.obj (𝟙_ D)
local notation "U" => 𝟙_ D
local notation "F" => T.toFunctor
open scoped TensorProduct
variable {H : Type u} [Ring H] [HopfAlgebra k H]

/-- Functions on the parameter scheme act on the family. On a tensor product
the two actions agree. The unit section lies over the identity and composition
is linear over the comultiplication of the coordinate ring. -/
structure Functions (k : Type u) [Field k] (H : Type u) [Ring H] [HopfAlgebra k H]
    {D : Type*} [Category* D] [TensorCategory k D] (T : Monad D) [IsBimonad T] where
  op (X : D) : H →ₗ[k] (T.obj X ⟶ T.obj X)
  natural (h : H) {X Y : D} (f : X ⟶ Y) : T.map f ≫ op Y h = op X h ≫ T.map f
  one (X : D) : op X 1 = 𝟙 _
  mul (X : D) (h g : H) : op X (h*g) = op X h ≫ op X g
  tensor₁ (h : H) (X Y : D) :
    op (X ⊗ Y) h ≫ δ T.toFunctor X Y = δ T.toFunctor X Y ≫ op X h ▷ T.obj Y
  tensor₂ (h : H) (X Y : D) :
    op (X ⊗ Y) h ≫ δ T.toFunctor X Y = δ T.toFunctor X Y ≫ T.obj X ◁ op Y h
  identity (h : H) (X : D) :
    T.η.app X ≫ op X h = Coalgebra.counit (R := k) h • T.η.app X
  product (h : H) : ∃ (n : ℕ) (u v : Fin n → H),
    Coalgebra.comul (R := k) h = ∑ j, u j ⊗ₜ[k] v j ∧
    ∀ X, T.μ.app X ≫ op X h = ∑ j, op (T.obj X) (u j) ≫ T.map (op X (v j)) ≫ T.μ.app X

attribute [reassoc] Functions.natural Functions.tensor₁ Functions.tensor₂ Functions.identity

def evaluation (e : H ≃ₗ[k] (T.obj (𝟙_ D) ⟶ 𝟙_ D)) (X : D) :
    H →ₗ[k] (T.obj X ⟶ T.obj X) where
  toFun h := left (F) (e h) X
  map_add' := by
    intros
    simp only [map_add,left,MonoidalPreadditive.add_whiskerRight,Preadditive.add_comp,
      Preadditive.comp_add]
  map_smul' := by
    intros
    simp only [map_smul,left,MonoidalLinear.smul_whiskerRight,Linear.smul_comp,Linear.comp_smul,
      RingHom.id_apply]

theorem identity_eval (f : T.obj (𝟙_ D) ⟶ 𝟙_ D) (X : D) :
    T.η.app X ≫ left (F) f X =
      IsSumOfTensorUnits.scalar k (T.η.app _ ≫ f) • T.η.app X := by
  rw [left,l,assoc,← T.η.naturality_assoc,IsBimonad.unit_tensor_assoc,
    ← tensorHom_id f,tensorHom_comp_tensorHom_assoc,comp_id]
  conv_lhs => rw [← TensorExactSequence.scalar_smul k (T.η.app _ ≫ f)]
  simp only [MonoidalCategory.tensorHom_def,MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp,Linear.comp_smul,id_whiskerRight,id_comp,leftUnitor_naturality,
    Iso.inv_hom_id_assoc,Functor.id_map]

def Functions.trace (b : Functions k H T) : H →ₗ[k] (T.obj (𝟙_ D) ⟶ 𝟙_ D) :=
  (Linear.rightComp k (K) (η (F))).comp (b.op (U))

theorem trace_eval (f : T.obj (𝟙_ D) ⟶ 𝟙_ D) :
    left (F) f (𝟙_ D) ≫ η (F) = f := by
  rw [left,assoc,assoc,← leftUnitor_naturality,← whisker_exchange_assoc,← assoc,
    ← at_unit,r,assoc,unitors_equal,rightUnitor_naturality,assoc,right_unitality_hom_assoc,
    ← T.map_comp_assoc,Iso.inv_hom_id,T.map_id,id_comp]

namespace Functions
variable {T} (b : Functions k H T)

theorem eval_left (h : H) (X : D) : left (F) (b.trace T h) X = b.op X h := by
  change left (F) (b.op (U) h ≫ η (F)) X = _
  rw [left,l,assoc,comp_whiskerRight,assoc,← b.tensor₁_assoc,b.natural_assoc,
    left_unitality_hom,← T.map_comp,Iso.inv_hom_id,T.map_id,comp_id]

theorem eval_right (h : H) (X : D) : right (F) (b.trace T h) X = b.op X h := by
  change right (F) (b.op (U) h ≫ η (F)) X = _
  rw [right,r,assoc,whiskerLeft_comp,assoc,← b.tensor₂_assoc,b.natural_assoc,
    right_unitality_hom,← T.map_comp,Iso.inv_hom_id,T.map_id,comp_id]

theorem cocommutative (s : Function.Surjective (b.trace T)) : Bimonad.Cocommutative T := by
  intro f X
  obtain ⟨h,rfl⟩ := s f
  simpa only [left,right,l,r,assoc] using (b.eval_left h X).trans (b.eval_right h X).symm

end Functions

end SchemeAction
end CatLib