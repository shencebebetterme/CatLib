/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:37:37 +08:00
-/
module

public import CatLib.TensorCategory.Module.TranslationDescent

/-!
# Reassociation of balanced bifunctors

For pairings `U, V, W, S`, a trilinear comparison sends
`V(U(m,n),p)` to `S(m,W(n,p))`. It must respect the two outer actions
and the balancings at the two interior categories. Each square is stated
before passage to any universal relative tensor product.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C D E K M N P L R X : Type*} [Category* C] [Category* D] [Category* E] [Category* K]
    [Category* M] [Category* N] [Category* P] [Category* L] [Category* R] [Category* X]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory K]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction D N] [MonoidalRightAction E N]
    [MonoidalLeftAction E P] [MonoidalRightAction K P]
    [MonoidalLeftAction C L] [MonoidalRightAction E L]
    [MonoidalLeftAction D R] [MonoidalRightAction K R]
    [MonoidalLeftAction C X] [MonoidalRightAction K X]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory E K P]
    [BimoduleCategory C E L] [BimoduleCategory D K R] [BimoduleCategory C K X]
    {U : BalancedBifunctor D M N L} {V : BalancedBifunctor E L P X}
    {W : BalancedBifunctor E N P R} {S : BalancedBifunctor D M R X}

variable (U V) in
/-- The left-associated composite `V(U(m,n),p)`. -/
def tripleLeft : M × N × P ⥤ X :=
  let xy := (CategoryTheory.Prod.fst M (N × P)).prod'
    (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.fst _ _) ⋙ U.toFunctor
  xy.prod' (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.snd _ _) ⋙ V.toFunctor

variable (W S) in
/-- The right-associated composite `S(m,W(n,p))`. -/
def tripleRight : M × N × P ⥤ X :=
  (𝟭 M).prod W.toFunctor ⋙ S.toFunctor

local notation "mn" m:max n:max => U.toFunctor.obj (m,n)
local notation "np" n:max p:max => W.toFunctor.obj (n,p)
variable (u : U.OuterActions C E) (v : V.OuterActions C K)
    (w : W.OuterActions D K) (s : S.OuterActions C K) (α : U.tripleLeft V ≅ W.tripleRight S)

/-- A comparison of triple products, linear at the outer actions and
balanced over both interior actions. -/
structure IsReassociation : Prop where
  /-- Intertwine the left action of `C`. -/
  left (A : C) (m : M) (n : N) (p : P) :
    (v.leftIso A (mn m n) p).hom ≫ (V.first p).map (u.leftIso A m n).hom ≫
        α.hom.app (A ⊙ₗ m,n,p) =
      A ⊴ₗ α.hom.app (m,n,p) ≫ (s.leftIso A m (np n p)).hom
  /-- Intertwine the right action of `K`. -/
  right (A : K) (m : M) (n : N) (p : P) :
    (v.rightIso (mn m n) p A).hom ≫ α.hom.app (m,n,p ⊙ᵣ A) =
      α.hom.app (m,n,p) ⊵ᵣ A ≫ (s.rightIso m (np n p) A).hom ≫
        (S.second m).map (w.rightIso n p A).hom
  /-- Commute with the first balancing, over `D`. -/
  balance₁ (A : D) (m : M) (n : N) (p : P) :
    (V.first p).map (U.balance m A n).hom ≫ α.hom.app (m,A ⊙ₗ n,p) =
      α.hom.app (m ⊙ᵣ A,n,p) ≫ (S.balance m A (np n p)).hom ≫
        (S.second m).map (w.leftIso A n p).hom
  /-- Commute with the second balancing, over `E`. -/
  balance₂ (A : E) (m : M) (n : N) (p : P) :
    (V.first p).map (u.rightIso m n A).inv ≫ (V.balance (mn m n) A p).hom ≫
        α.hom.app (m,n,A ⊙ₗ p) =
      α.hom.app (m,n ⊙ᵣ A,p) ≫ (S.second m).map (W.balance n A p).hom

end CatLib.BalancedBifunctor
