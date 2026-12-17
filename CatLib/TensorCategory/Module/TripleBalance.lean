/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:43:54 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedSliceShift

/-!
# The second balancing of a universal triple product

Factor `S(m,W(n,p))` through `U(m,n)` first. For fixed `e` and `p`,
the comparison `Y(l · e,p) ≅ Y(l,e · p)` is determined by the formula on
`l = U(m,n)`. Its existence uses the balancing of `W` as a module map.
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
    [∀ e : E, PreservesFiniteColimits (actionRight L e)]
    [∀ e : E, (actionRight L e).Linear k]

local notation "T" => U.toRelativeDeligneTensorProduct
local notation "B" => w.sliceFamily W.property S
local notation "𝒴" => U.toRelativeDeligneTensorProduct.liftFamily (B)
local notation "mn" m:max n:max => U.tensor.obj.toFunctor.obj (m,n)
local notation "a" p:max m:max n:max => U.toRelativeDeligneTensorProduct.familyIso (B) p m n

/-- Before descending the second balancing, the two bracketings agree
on pure tensors, with the outer lineator in the first pairing. -/
def balanceOnSlices (e : E) (p : P) : U.tensor.obj.postcompose (actionRight L e ⋙ (𝒴).obj p) ≅
    U.tensor.obj.postcompose ((𝒴).obj (e ⊙ₗ p)) :=
  U.outer.shiftSlice (Y := (𝒴).obj p) (F := w.leftSlice p) (S := S.obj)
    ((T).liftIso ((B).obj p)) e ≪≫ S.obj.pullLeftIso (w.sliceBalance e p) ≪≫
      ((T).liftIso ((B).obj (e ⊙ₗ p))).symm

/-- The balancing of the descended family, natural in the first input. -/
def tripleBalance (e : E) (p : P) :
    actionRight L e ⋙ (𝒴).obj p ≅ (𝒴).obj (e ⊙ₗ p) :=
  (T).isoOfRestriction
    ⟨_, rightExactLinear_comp k X (F := actionRight L e) (G := (𝒴).obj p)
      ⟨inferInstanceAs (PreservesFiniteColimits _), inferInstance⟩ ((T).liftFamily_exact (B) p)⟩
    ((T).lift ((B).obj (e ⊙ₗ p))) (U.balanceOnSlices W w S e p)

/-- On `U(m,n)` the descended balancing is the original one of `W`,
conjugated by the two slice comparisons. -/
@[reassoc] theorem tripleBalance_app (e : E) (p : P) (m : M) (n : N) :
    (U.tripleBalance W w S e p).hom.app (mn m n) ≫ (a (e ⊙ₗ p) m n).hom =
      ((𝒴).obj p).map (U.outer.rightIso m n e).hom ≫ (a p m (n ⊙ᵣ e)).hom ≫
        (S.obj.second m).map (W.obj.balance n e p).hom := by
  let H := relativeDeligneRestriction X k U.tensor
  let := (T).universal X
  let F : RightExactLinearFunctor k L X :=
    ⟨_, rightExactLinear_comp k X (F := actionRight L e) (G := (𝒴).obj p)
      ⟨inferInstanceAs (PreservesFiniteColimits _), inferInstance⟩ ((T).liftFamily_exact (B) p)⟩
  let G := (T).lift ((B).obj (e ⊙ₗ p))
  let i : H.obj F ≅ H.obj G := ObjectProperty.isoMk _ (U.balanceOnSlices W w S e p)
  have h : (U.tripleBalance W w S e p).hom.app (mn m n) =
      (U.balanceOnSlices W w S e p).hom.hom.app (m,n) :=
    congrArg (fun t : H.obj F ⟶ H.obj G => t.hom.hom.app (m,n))
      (H.asEquivalence.fullyFaithfulFunctor.map_preimage i.hom)
  rw [h]
  change ((((𝒴).obj p).map (U.outer.rightIso m n e).hom ≫ (a p m (n ⊙ᵣ e)).hom) ≫
      (S.obj.second m).map (W.obj.balance n e p).hom ≫ (a (e ⊙ₗ p) m n).inv) ≫ _ = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end CatLib.BimoduleTensorProduct
