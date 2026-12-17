/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:46:54 +08:00
-/
module

public import CatLib.TensorCategory.Module.TripleBalance

/-!
# The balanced pairing obtained from a triple product

Moving a tensor product in the second balancing uses associativity of
the outer right lineator followed by associativity of the original
balancing. All identities are first verified on `U(m,n)`.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleTensorProduct
open CategoryTheory MonoidalCategory MonoidalRightAction Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u v

variable {k : Type*} [Field k] {C D E K M N P L R : Type*} {X : Type u}
    [Category* C] [Category* D] [Category* E] [Category* K]
    [Category* M] [Category* N] [Category* P] [Category* L] [Category* R] [Category.{v} X]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory K]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction D N] [MonoidalRightAction E N]
    [MonoidalLeftAction E P] [MonoidalRightAction K P]
    [MonoidalLeftAction C L] [MonoidalRightAction E L]
    [MonoidalLeftAction D R] [MonoidalRightAction K R]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory E K P]
    [BimoduleCategory C E L] [BimoduleCategory D K R]
    [Abelian M] [Abelian N] [Abelian P] [Abelian L] [Abelian R] [Abelian X]
    [Linear k M] [Linear k N] [Linear k P] [Linear k L] [Linear k R] [Linear k X]
    (U : BimoduleTensorProduct.{v,u} k C D E M N L)
    (W : RightExactBalancedFunctor E N P R k) (w : W.obj.OuterActions D K)
    (S : RightExactBalancedFunctor D M R X k)

local notation "T" => U.toRelativeDeligneTensorProduct
local notation "B" => w.sliceFamily W.property S
local notation "𝒴" => U.toRelativeDeligneTensorProduct.liftFamily (B)
local notation "mn" m:max n:max => U.tensor.obj.toFunctor.obj (m,n)
local notation "a" p:max m:max n:max => U.toRelativeDeligneTensorProduct.familyIso (B) p m n

local notation "bc" e:max p:max l:max => NatTrans.app (Iso.hom (U.tripleBalance W w S e p)) l

@[reassoc] theorem tripleMiddle (p : P) (m : M) {n n' : N} (f : n ⟶ n') :
    ((𝒴).obj p).map ((U.tensor.obj.second m).map f) ≫ (a p m n').hom =
      (a p m n).hom ≫ (S.obj.second m).map ((W.obj.first p).map f) :=
  (T).familyIso_input (B) p (𝟙 m) f

@[reassoc] theorem tripleLast {p q : P} (f : p ⟶ q) (m : M) (n : N) :
    ((𝒴).map f).app (mn m n) ≫ (a q m n).hom =
      (a p m n).hom ≫ (S.obj.second m).map ((W.obj.second n).map f) :=
  (T).familyIso_natural (B) f m n

variable [∀ e : E, PreservesFiniteColimits (actionRight L e)] [∀ e : E, (actionRight L e).Linear k]
open Functor.LaxRightLinear
theorem tripleBalance_natural {e e' : E} {p p' : P} (g : e ⟶ e') (h : p ⟶ p') (m : M) (n : N) :
    ((𝒴).obj p).map ((mn m n) ⊴ᵣ g) ≫ ((𝒴).map h).app ((mn m n) ⊙ᵣ e') ≫ bc e' p' (mn m n) =
      bc e p (mn m n) ≫ ((𝒴).map (g ⊙ₗₘ h)).app (mn m n) := by
  let := U.outer.rightLinear m
  have q : (mn m n) ⊴ᵣ g ≫ (U.outer.rightIso m n e').hom =
      (U.outer.rightIso m n e).hom ≫ (U.tensor.obj.second m).map (n ⊴ᵣ g) :=
    μᵣ_naturality_right (U.tensor.obj.second m) n g
  have t : (W.obj.first p).map (n ⊴ᵣ g) ≫ (W.obj.second (n ⊙ᵣ e')).map h ≫
      (W.obj.balance n e' p').hom =
      (W.obj.balance n e p).hom ≫ (W.obj.second n).map (g ⊙ₗₘ h) := by
    have r := W.obj.naturality (𝟙 n) g h
    rw [id_actionHom] at r
    change W.obj.toFunctor.map (_ ×ₘ 𝟙 _) ≫ W.obj.toFunctor.map (𝟙 _ ×ₘ _) ≫ _ = _
    rw [← W.obj.toFunctor.map_comp_assoc]
    simpa using r
  apply (cancel_mono (a (e' ⊙ₗ p') m n).hom).mp
  simp only [Category.assoc, tripleBalance_app, tripleLast, tripleBalance_app_assoc]
  erw [← ((𝒴).map h).naturality_assoc, ← ((𝒴).obj p).map_comp_assoc, q, ((𝒴).obj p).map_comp,
    Category.assoc, tripleLast_assoc, tripleMiddle_assoc, ← (S.obj.second m).map_comp,
    ← (S.obj.second m).map_comp, t, (S.obj.second m).map_comp]
  rfl

theorem tripleBalance_assoc (e e' : E) (p : P) (m : M) (n : N) :
    ((𝒴).obj p).map (αᵣ (mn m n) e e').hom ≫
      bc e' p ((mn m n) ⊙ᵣ e) ≫ bc e (e' ⊙ₗ p) (mn m n) =
      bc (e ⊗ e') p (mn m n) ≫ ((𝒴).map (αₗ e e' p).hom).app (mn m n) := by
  let := U.outer.rightLinear m
  have q : (αᵣ (mn m n) e e').hom ≫ (U.outer.rightIso m n e).hom ⊵ᵣ e' ≫
      (U.outer.rightIso m (n ⊙ᵣ e) e').hom =
      (U.outer.rightIso m n (e ⊗ e')).hom ≫ (U.tensor.obj.second m).map (αᵣ n e e').hom :=
    (μᵣ_associativity (U.tensor.obj.second m) n e e').symm
  have t : (W.obj.first p).map (αᵣ n e e').hom ≫ (W.obj.balance (n ⊙ᵣ e) e' p).hom ≫
      (W.obj.balance n e (e' ⊙ₗ p)).hom =
      (W.obj.balance n (e ⊗ e') p).hom ≫ (W.obj.second n).map (αₗ e e' p).hom :=
    W.obj.associativity n e e' p
  apply (cancel_mono (a (e ⊙ₗ e' ⊙ₗ p) m n).hom).mp
  simp only [Category.assoc, tripleBalance_app, tripleLast, tripleBalance_app_assoc]
  erw [← (U.tripleBalance W w S e' p).hom.naturality_assoc, tripleBalance_app_assoc,
    ← ((𝒴).obj p).map_comp_assoc, ← ((𝒴).obj p).map_comp_assoc, Category.assoc (αᵣ _ _ _).hom, q, ((𝒴).obj p).map_comp,
    Category.assoc, tripleMiddle_assoc, ← (S.obj.second m).map_comp, ← (S.obj.second m).map_comp,
    t, (S.obj.second m).map_comp]
  rfl

theorem tripleBalance_unit (p : P) (m : M) (n : N) :
    bc (𝟙_ E) p (mn m n) ≫ ((𝒴).map (λₗ[E] p).hom).app (mn m n) =
      ((𝒴).obj p).map (ρᵣ[E] (mn m n)).hom := by
  let := U.outer.rightLinear m
  have q : (ρᵣ[E] (mn m n)).hom = (U.outer.rightIso m n (𝟙_ E)).hom ≫
      (U.tensor.obj.second m).map (ρᵣ[E] n).hom := μᵣ_unitality (C := E) (U.tensor.obj.second m) n
  have t : (W.obj.balance n (𝟙_ E) p).hom ≫ (W.obj.second n).map (λₗ[E] p).hom =
      (W.obj.first p).map (ρᵣ[E] n).hom := W.obj.unit n p
  apply (cancel_mono (a p m n).hom).mp
  erw [Category.assoc, tripleLast, tripleBalance_app_assoc, ← (S.obj.second m).map_comp, t,
    q, ((𝒴).obj p).map_comp, Category.assoc, tripleMiddle]

end CatLib.BimoduleTensorProduct
