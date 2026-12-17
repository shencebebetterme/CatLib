/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:00:52 +08:00
-/
module

public import CatLib.TensorCategory.Module.TripleRightLineator

/-!
# Compatibility of the transported right lineator with both balances

When the balancing over `D` moves the first middle factor, the square
uses interchange on `W`. The `E`-balancing uses the corresponding
interchange on the last input module `P`.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor.TripleRight
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C D E K M N P L R X Y : Type*} [Category* C] [Category* D] [Category* E] [Category* K]
    [Category* M] [Category* N] [Category* P] [Category* L] [Category* R] [Category* X] [Category* Y]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory K]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction D N] [MonoidalRightAction E N]
    [MonoidalLeftAction E P] [MonoidalRightAction K P]
    [MonoidalLeftAction C L] [MonoidalRightAction E L]
    [MonoidalLeftAction D R] [MonoidalRightAction K R]
    [MonoidalLeftAction C X] [MonoidalRightAction K X]
    [MonoidalLeftAction C Y] [MonoidalRightAction K Y]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory E K P]
    [BimoduleCategory C E L] [BimoduleCategory D K R] [BimoduleCategory C K X] [BimoduleCategory C K Y]
    {U : BalancedBifunctor D M N L} {V : BalancedBifunctor E L P X}
    {W : BalancedBifunctor E N P R} {S : BalancedBifunctor D M R Y}
open MonoidalOpposite MonoidalRightAction Functor.LaxLeftLinear Functor.LaxRightLinear
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
local notation "mn" m:max n:max => U.toFunctor.obj (m,n)
local notation "np" n:max p:max => W.toFunctor.obj (n,p)
local notation "lhsT" => U.tripleLeft V
local notation "rhs" => W.tripleRight S
variable (u : U.OuterActions C E) (v : V.OuterActions C K)
    (w : W.OuterActions D K) (s : S.OuterActions C K)
    (J : X ⥤ Y) (α : U.tripleLeft V ⋙ J ≅ W.tripleRight S) (A : K)

local notation "μ" i:max => lineator v w s J α A i
variable
    (bal₁ : ∀ d m n p,
      J.map ((V.first p).map (U.balance m d n).hom) ≫ α.hom.app (m,d ⊙ₗ n,p) =
        α.hom.app (m ⊙ᵣ d,n,p) ≫ (S.balance m d (W.toFunctor.obj (n,p))).hom ≫
          (S.second m).map (w.leftIso d n p).hom)
    (bal₂ : ∀ x m n p,
      J.map ((V.first p).map (u.rightIso m n x).inv ≫
        (V.balance (U.toFunctor.obj (m,n)) x p).hom) ≫ α.hom.app (m,n,x ⊙ₗ p) =
      α.hom.app (m,n ⊙ᵣ x,p) ≫ (S.second m).map (W.balance n x p).hom)

include bal₁ in
/-- Sliding the first middle factor commutes with the right action. -/
theorem first_balance (d : D) (m : M) (n : N) (p : P) :
    J.map ((V.first p).map (U.balance m d n).hom) ⊵ᵣ A ≫
        (μ (m,d ⊙ₗ n,p)).hom =
      (μ (m ⊙ᵣ d,n,p)).hom ≫ J.map ((V.first p).map (U.balance m d n).hom ⊵ᵣ A) := by
  refine naturality_of_shift v w s J α A (i := (m ⊙ᵣ d,n,p)) (j := (m,d ⊙ₗ n,p))
    _ _ _ _ (bal₁ d m n p) (bal₁ d m n (p ⊙ᵣ A)) (v.right_naturality _ p A) ?_
  let := s.rightLinear m
  let := s.rightLinear (m ⊙ᵣ d)
  let := w.rightLinear n
  let := w.rightLinear (d ⊙ₗ n)
  have t := s.balance_right m d (np n p) A
  have k := w.interchange d n p A
  have b := S.balance_second m d (w.rightIso n p A).hom
  erw [comp_actionHomLeft, Category.assoc, μᵣ_naturality_left_assoc (S.second m) _ A,
    ← reassoc_of% t]
  simp only [Functor.mapIso_hom]
  erw [← (S.second m).map_comp, ← (S.second m).map_comp, k,
    (S.second m).map_comp, ← reassoc_of% b]
  rfl


include bal₂ in
/-- The second balancing square also uses interchange on the last factor,
`x · (p · A) ≅ (x · p) · A`. -/
theorem second_balance (x : E) (m : M) (n : N) (p : P) :
    J.map ((V.first p).map (u.rightIso m n x).inv ≫ (V.balance (U.toFunctor.obj (m,n)) x p).hom) ⊵ᵣ A ≫
        (μ (m,n,x ⊙ₗ p)).hom =
      (μ (m,n ⊙ᵣ x,p)).hom ≫ J.map
        (((V.first p).map (u.rightIso m n x).inv ≫ (V.balance (U.toFunctor.obj (m,n)) x p).hom) ⊵ᵣ A) := by
  let q := μₗ (actionRight P A) x p
  let f := (V.first (p ⊙ᵣ A)).map (u.rightIso m n x).inv ≫
    (V.balance (mn m n) x (p ⊙ᵣ A)).hom
  let g := (S.second m).map (W.balance n x (p ⊙ᵣ A)).hom
  refine naturality_of_shift v w s J α A (i := (m,n ⊙ᵣ x,p)) (j := (m,n,x ⊙ₗ p))
    _ _ (f ≫ (V.second (mn m n)).map q)
    (g ≫ (S.second m).map ((W.second n).map q)) (bal₂ x m n p) ?_ ?_ ?_
  · have t : J.map ((V.second (mn m n)).map q) ≫ α.hom.app (m,n,(x ⊙ₗ p) ⊙ᵣ A) =
        α.hom.app (m,n,x ⊙ₗ (p ⊙ᵣ A)) ≫ (S.second m).map ((W.second n).map q) := by
      have eq := α.hom.naturality (𝟙 m ×ₘ (𝟙 n ×ₘ q))
      change J.map (V.toFunctor.map (U.toFunctor.map (𝟙 (m,n)) ×ₘ q)) ≫ _ = _ at eq
      rw [U.toFunctor.map_id] at eq
      exact eq
    erw [J.map_comp, Category.assoc, t, reassoc_of% (bal₂ x m n (p ⊙ᵣ A))]
    rfl
  · dsimp only [f]
    erw [comp_actionHomLeft, Category.assoc, ← v.balance_right,
      reassoc_of% v.right_naturality, Category.assoc]
    rfl
  · let := s.rightLinear m
    dsimp only [g]
    erw [μᵣ_naturality_left_assoc (S.second m) _ A, Functor.mapIso_hom, Functor.mapIso_hom,
      ← (S.second m).map_comp, ← w.balance_right]
    simp only [Functor.map_comp]
    rfl

end CatLib.BalancedBifunctor.TripleRight
