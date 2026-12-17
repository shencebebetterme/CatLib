/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:42:38 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedSlices
public import CatLib.TensorCategory.Module.BalancedCentralTranslations

/-!
# Moving the second balancing past the first one

For `U : M × N ⥤ L` with outer actions and `Y(U(m,n)) ≅ S(m,F(n))`,
applying the right action by `e` gives a balanced isomorphism
`Y(U(m,n) · e) ≅ S(m,F(n · e))`. This is the compatibility needed to
descend the remaining balancing for a triple product.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor.OuterActions
open CategoryTheory MonoidalCategory MonoidalRightAction
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C D E M N P L R X : Type*} [Category* C] [Category* D] [Category* E]
    [Category* M] [Category* N] [Category* P] [Category* L] [Category* R] [Category* X]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction D N] [MonoidalRightAction E N]
    [MonoidalLeftAction E P] [MonoidalRightAction C P]
    [MonoidalLeftAction C L] [MonoidalRightAction E L]
    [MonoidalLeftAction D R] [MonoidalRightAction C R]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory E C P]
    [BimoduleCategory C E L] [BimoduleCategory D C R]
    {U : BalancedBifunctor D M N L} (u : U.OuterActions C E)
    {W : BalancedBifunctor E N P R} (w : W.OuterActions D C)

local notation "r" e:max => CategoryTheory.Functor.obj (BimoduleCategory.rightTranslations (inferInstance : BimoduleCategory D E N)) e

/-- The balancing of `W` is an equivariant isomorphism in the first variable. -/
def sliceBalance (e : E) (p : P) :
    (r e).comp (w.leftSlice p) ≅ w.leftSlice (e ⊙ₗ p) := by
  let i : ((r e).comp (w.leftSlice p)).toFunctor ≅ (w.leftSlice (e ⊙ₗ p)).toFunctor :=
    NatIso.ofComponents (fun n => W.balance n e p) (by
      intro n n' f
      exact (W.balance_first f e p).symm)
  have h : IsModuleNatTrans D i.hom := by
    intro A n
    exact (Category.assoc _ _ _).trans (w.balance_left A n e p)
  exact ModuleFunctor.isoMk i h (h.inv i)

variable {Y : L ⥤ X} {F : ModuleFunctor D N R} {S : BalancedBifunctor D M R X}
    (a : U.postcompose Y ≅ S.pullLeft F)
local notation "J" => F.toFunctor

/-- Shift the slice comparison by the right action of `e`. -/
def shiftSlice (e : E) : U.postcompose (actionRight L e ⋙ Y) ≅
    S.pullLeft ((r e).comp F) := by
  let i : (U.postcompose (actionRight L e ⋙ Y)).toFunctor ≅
      (S.pullLeft ((r e).comp F)).toFunctor := NatIso.ofComponents
    (fun t => Y.mapIso (u.rightIso t.1 t.2 e) ≪≫ (forget.mapIso a).app (t.1,t.2 ⊙ᵣ e))
    (by
      rintro ⟨m,n⟩ ⟨m',n'⟩ f
      change Y.map (U.toFunctor.map (f.1 ×ₘ f.2) ⊵ᵣ e) ≫ Y.map (u.rightIso m' n' e).hom ≫
          a.hom.hom.app (m', n' ⊙ᵣ e) = (Y.map (u.rightIso m n e).hom ≫ a.hom.hom.app _) ≫ _
      rw [← Y.map_comp_assoc, u.right_map, Y.map_comp, Category.assoc, Category.assoc]
      exact congrArg (Y.map (u.rightIso m n e).hom ≫ ·) (a.hom.hom.naturality (f.1 ×ₘ (f.2 ⊵ᵣ e))))
  refine isoMk i ?_
  intro m d n
  have b : (U.balance m d n).hom ⊵ᵣ e ≫ (u.rightIso m (d ⊙ₗ n) e).hom =
      (u.rightIso (m ⊙ᵣ d) n e).hom ≫ (U.balance m d (n ⊙ᵣ e)).hom ≫
        (U.second m).map (μₗ (actionRight N e) d n) := (u.balance_right m d n e).symm
  have q := a.hom.hom.naturality (𝟙 m ×ₘ μₗ (actionRight N e) d n)
  have t := a.hom.comm m d (n ⊙ᵣ e)
  change Y.map ((U.balance m d n).hom ⊵ᵣ e) ≫
      Y.map (u.rightIso m (d ⊙ₗ n) e).hom ≫ a.hom.hom.app (m,(d ⊙ₗ n) ⊙ᵣ e) =
    (Y.map (u.rightIso (m ⊙ᵣ d) n e).hom ≫ a.hom.hom.app (m ⊙ᵣ d,n ⊙ᵣ e)) ≫
      (S.balance m d _).hom ≫ (S.second m).map
        (μₗ J d (n ⊙ᵣ e) ≫ (J).map (μₗ (actionRight N e) d n))
  rw [← Y.map_comp_assoc, b, Y.map_comp, Y.map_comp, Category.assoc, Category.assoc, Category.assoc]
  erw [q, reassoc_of% t, (S.second m).map_comp]
  change _ ≫ _ ≫ ((_ ≫ _) ≫ _) = _
  rw [Category.assoc]
  rfl

end CatLib.BalancedBifunctor.OuterActions
