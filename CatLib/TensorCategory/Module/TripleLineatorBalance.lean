/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:02:02 +08:00
-/
module

public import CatLib.TensorCategory.Module.TripleLeftSlices

/-! # Both balancing squares for the induced left lineator

At the first balancing move insert the interchange of the first argument.
At the second move the interchange on `U(m,n)` cancels the right lineator
of the first pairing with the left one of the second pairing.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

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
    (u : U.OuterActions C E) (v : V.OuterActions C K) (w : W.OuterActions D K)
    (s : S.OuterActions C K) (J : X ⥤ Y) (i : U.tripleLeft V ⋙ J ≅ W.tripleRight S)
local notation "mn" m:max n:max => U.toFunctor.obj (m,n)
local notation "np" n:max p:max => W.toFunctor.obj (n,p)
local notation "F" n:max p:max => ModuleFunctor.comp (u.leftSlice n) (v.leftSlice p)
local notation "H" n:max p:max => s.leftSlice (np n p)
local notation "a" n:max p:max => fun m => Iso.app i (m,n,p)
local notation "l" m:max n:max p:max => V.toFunctor.obj (U.toFunctor.obj (m,n),p)

local notation "t" A:max m:max n:max p:max => tripleLineator u v s J i A m n p

variable (bal₁ : ∀ d m n p,
    J.map ((V.first p).map (U.balance m d n).hom) ≫ i.hom.app (m,d ⊙ₗ n,p) =
      i.hom.app (m ⊙ᵣ d,n,p) ≫ (S.balance m d (W.toFunctor.obj (n,p))).hom ≫
        (S.second m).map (w.leftIso d n p).hom)
    (bal₂ : ∀ x m n p,
    J.map ((V.first p).map (u.rightIso m n x).inv ≫ (V.balance (U.toFunctor.obj (m,n)) x p).hom) ≫
      i.hom.app (m,n,x ⊙ₗ p) =
      i.hom.app (m,n ⊙ᵣ x,p) ≫ (S.second m).map (W.balance n x p).hom)

include bal₁ in
/-- Naturality at the move across the first pair of factors. -/
theorem tripleLineator_balance₁ (A : C) (m : M) (d : D) (n : N) (p : P) :
    A ⊴ₗ J.map ((V.first p).map (U.balance m d n).hom) ≫ (t A m (d ⊙ₗ n) p).hom =
      (t A (m ⊙ᵣ d) n p).hom ≫ J.map (A ⊴ₗ (V.first p).map (U.balance m d n).hom) := by
  let := v.leftLinear p
  let r := μₗ (MonoidalRightAction.actionRight M d) A m
  let r' := (V.first p).map ((U.first n).map r)
  let b := (V.first p).map (U.balance (A ⊙ₗ m) d n).hom
  let r'' := (S.first (np n p)).map r
  let c := (S.balance (A ⊙ₗ m) d (np n p)).hom ≫ (S.second (A ⊙ₗ m)).map (w.leftIso d n p).hom
  refine ModuleFunctor.inducedLineator_naturality J (F n p) (H n p) (a n p)
    (F' := F (d ⊙ₗ n) p) (G' := H (d ⊙ₗ n) p) (a (d ⊙ₗ n) p)
    (m := m ⊙ᵣ d) (n := m) A _ _ (r' ≫ b) (r'' ≫ c) (bal₁ d m n p) ?_ ?_ ?_
  · have z := triple_natural_first J i r n p
    have y := bal₁ d (A ⊙ₗ m) n p
    dsimp only [r',b,r'',c]
    erw [J.map_comp, Category.assoc, y, ← Category.assoc, z, Category.assoc]
    rfl
  · change _ ≫ (v.leftIso A (mn m (d ⊙ₗ n)) p).hom ≫ (V.first p).map (u.leftIso A m (d ⊙ₗ n)).hom =
      ((v.leftIso A (mn (m ⊙ᵣ d) n) p).hom ≫ (V.first p).map (u.leftIso A (m ⊙ᵣ d) n).hom) ≫ _
    dsimp only [r',b]
    erw [μₗ_naturality_right_assoc (V.first p), ← (V.first p).map_comp, ← u.balance_left,
      (V.first p).map_comp, (V.first p).map_comp, Category.assoc]
    rfl
  · change _ ≫ (s.leftIso A m (np (d ⊙ₗ n) p)).hom =
      (s.leftIso A (m ⊙ᵣ d) (np n p)).hom ≫ _
    dsimp only [r'',c]
    erw [actionHomRight_comp, Category.assoc, s.left_naturality, ← reassoc_of% s.balance_left]
    rfl

include bal₂ in
/-- Naturality at the second move, which uses the inverse of the outer
right lineator of `U` before applying the balancing of `V`. -/
theorem tripleLineator_balance₂ (A : C) (m : M) (n : N) (x : E) (p : P) :
    A ⊴ₗ J.map ((V.first p).map (u.rightIso m n x).inv ≫ (V.balance (mn m n) x p).hom) ≫
      (t A m n (x ⊙ₗ p)).hom =
    (t A m (n ⊙ᵣ x) p).hom ≫ J.map (A ⊴ₗ ((V.first p).map (u.rightIso m n x).inv ≫
      (V.balance (mn m n) x p).hom)) := by
  let := v.leftLinear p
  refine ModuleFunctor.inducedLineator_naturality J (F (n ⊙ᵣ x) p) (H (n ⊙ᵣ x) p) (a (n ⊙ᵣ x) p)
    (F' := F n (x ⊙ₗ p)) (G' := H n (x ⊙ₗ p)) (a n (x ⊙ₗ p))
    (m := m) (n := m) A _ _ _ _ (bal₂ x m n p) (bal₂ x (A ⊙ₗ m) n p) ?_
    (s.left_naturality A m (W.balance n x p).hom)
  have q : A ⊴ₗ (u.rightIso m n x).inv ≫
      μₗ (MonoidalRightAction.actionRight L x) A (mn m n) ≫ (u.leftIso A m n).hom ⊵ᵣ x =
      (u.leftIso A m (n ⊙ᵣ x)).hom ≫ (u.rightIso (A ⊙ₗ m) n x).inv := by
    apply (cancel_epi (A ⊴ₗ (u.rightIso m n x).hom)).mp
    apply (cancel_mono (u.rightIso (A ⊙ₗ m) n x).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      ← actionHomRight_comp_assoc, Iso.hom_inv_id, actionHomRight_id, Category.id_comp]
    exact u.interchange A m n x
  change A ⊴ₗ (_ ≫ _) ≫ (v.leftIso A (mn m n) (x ⊙ₗ p)).hom ≫ (V.first (x ⊙ₗ p)).map (u.leftIso A m n).hom =
    ((v.leftIso A (mn m (n ⊙ᵣ x)) p).hom ≫ (V.first p).map (u.leftIso A m (n ⊙ᵣ x)).hom) ≫ _
  have t' := V.balance_first (u.leftIso A m n).hom x p
  erw [actionHomRight_comp, Category.assoc, ← reassoc_of% v.balance_left, t',
    μₗ_naturality_right_assoc (V.first p), ← (V.first p).map_comp_assoc,
    ← (V.first p).map_comp_assoc, Category.assoc (A ⊴ₗ _), q, (V.first p).map_comp]
  simp only [Category.assoc]
  rfl

end CatLib.BalancedBifunctor
