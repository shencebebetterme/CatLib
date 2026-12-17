/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:00:25 +08:00
-/
module

public import CatLib.TensorCategory.Module.InducedLineators
public import CatLib.TensorCategory.Module.BalancedTriple
public import CatLib.TensorCategory.Module.BalancedSlices

/-! # The left lineator on triple generators

A balanced comparison `J(V(U(m,n),p)) ≅ S(m,W(n,p))` determines a left
lineator on every pure tensor by varying the first argument `m`. Its
naturality on the generators includes both of the inner balancing moves.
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

omit [BimoduleCategory D E N] in
/-- Restrict simultaneous naturality to morphisms in the three inputs. -/
theorem triple_natural {m m' : M} {n n' : N} {p p' : P} (f : m ⟶ m') (g : n ⟶ n') (h : p ⟶ p') :
    J.map (V.toFunctor.map (U.toFunctor.map (f ×ₘ g) ×ₘ h)) ≫ i.hom.app (m',n',p') =
      i.hom.app (m,n,p) ≫ S.toFunctor.map (f ×ₘ W.toFunctor.map (g ×ₘ h)) :=
  i.hom.naturality (f ×ₘ g ×ₘ h)

omit [BimoduleCategory D E N] in
theorem triple_natural_first {m m' : M} (f : m ⟶ m') (n : N) (p : P) :
    J.map ((V.first p).map ((U.first n).map f)) ≫ i.hom.app (m',n,p) =
      i.hom.app (m,n,p) ≫ (S.first (np n p)).map f := by
  have h := triple_natural J i f (𝟙 n) (𝟙 p)
  rw [show (𝟙 n ×ₘ 𝟙 p) = 𝟙 (n,p) from rfl, W.toFunctor.map_id] at h
  exact h

omit [BimoduleCategory D E N] in
theorem triple_natural_last (m : M) (n : N) {p p' : P} (f : p ⟶ p') :
    J.map ((V.second (mn m n)).map f) ≫ i.hom.app (m,n,p') =
      i.hom.app (m,n,p) ≫ (S.second m).map ((W.second n).map f) := by
  have h := triple_natural J i (𝟙 m) (𝟙 n) f
  rw [show (𝟙 m ×ₘ 𝟙 n) = 𝟙 (m,n) from rfl, U.toFunctor.map_id] at h
  exact h

/-- The proposed component `A · J(x) ≅ J(A · x)` at `x = V(U(m,n),p)`. -/
def tripleLineator (A : C) (m : M) (n : N) (p : P) :
    A ⊙ₗ J.obj (l m n p) ≅ J.obj (A ⊙ₗ l m n p) :=
  ModuleFunctor.inducedLineator J (F n p) (H n p) (a n p) A m

local notation "t" A:max m:max n:max p:max => tripleLineator u v s J i A m n p

/-- The component is characterized by the first outer action square. -/
theorem tripleLineator_app (A : C) (m : M) (n : N) (p : P) :
    (t A m n p).hom ≫ J.map ((v.leftIso A (mn m n) p).hom ≫ (V.first p).map (u.leftIso A m n).hom) ≫
        i.hom.app (A ⊙ₗ m,n,p) =
      A ⊴ₗ i.hom.app (m,n,p) ≫ (s.leftIso A m (np n p)).hom :=
  ModuleFunctor.inducedLineator_app J (F n p) (H n p) (a n p) A m

theorem tripleLineator_first (A : C) {m m' : M} (f : m ⟶ m') (n : N) (p : P) :
    A ⊴ₗ J.map ((V.first p).map ((U.first n).map f)) ≫ (t A m' n p).hom =
      (t A m n p).hom ≫ J.map (A ⊴ₗ (V.first p).map ((U.first n).map f)) :=
  ModuleFunctor.inducedLineator_naturality J (F n p) (H n p) (a n p)
    (F' := F n p) (G' := H n p) (a n p) (m := m) (n := m') A _ _ _ _
    (triple_natural_first J i f n p) (triple_natural_first J i (A ⊴ₗ f) n p)
    (μₗ_naturality_right (F n p).toFunctor A f) (μₗ_naturality_right (H n p).toFunctor A f)

theorem tripleLineator_middle (A : C) (m : M) {n n' : N} (f : n ⟶ n') (p : P) :
    A ⊴ₗ J.map ((V.first p).map ((U.second m).map f)) ≫ (t A m n' p).hom =
      (t A m n p).hom ≫ J.map (A ⊴ₗ (V.first p).map ((U.second m).map f)) := by
  let := v.leftLinear p
  refine ModuleFunctor.inducedLineator_naturality J (F n p) (H n p) (a n p)
    (F' := F n' p) (G' := H n' p) (a n' p) (m := m) (n := m) A _
    ((S.second m).map ((W.first p).map f)) ((V.first p).map ((U.second (A ⊙ₗ m)).map f))
    ((S.second (A ⊙ₗ m)).map ((W.first p).map f)) (triple_natural J i (𝟙 m) f (𝟙 p))
    (triple_natural J i (𝟙 _) f (𝟙 p)) ?_ (s.left_naturality A m _)
  change _ ≫ (v.leftIso A (mn m n') p).hom ≫ (V.first p).map (u.leftIso A m n').hom =
    ((v.leftIso A (mn m n) p).hom ≫ (V.first p).map (u.leftIso A m n).hom) ≫ _
  erw [μₗ_naturality_right_assoc (V.first p), ← (V.first p).map_comp, u.left_naturality,
    (V.first p).map_comp, Category.assoc]
  rfl

theorem tripleLineator_last (A : C) (m : M) (n : N) {p p' : P} (f : p ⟶ p') :
    A ⊴ₗ J.map ((V.second (mn m n)).map f) ≫ (t A m n p').hom =
      (t A m n p).hom ≫ J.map (A ⊴ₗ (V.second (mn m n)).map f) := by
  refine ModuleFunctor.inducedLineator_naturality J (F n p) (H n p) (a n p)
    (F' := F n p') (G' := H n p') (a n p') (m := m) (n := m) A _
    ((S.second m).map ((W.second n).map f)) ((V.second (mn (A ⊙ₗ m) n)).map f)
    ((S.second (A ⊙ₗ m)).map ((W.second n).map f)) (triple_natural_last J i m n f)
    (triple_natural_last J i _ n f) ?_ (s.left_naturality A m _)
  change _ ≫ (v.leftIso A (mn m n) p').hom ≫ (V.first p').map (u.leftIso A m n).hom =
    ((v.leftIso A (mn m n) p).hom ≫ (V.first p).map (u.leftIso A m n).hom) ≫ _
  erw [reassoc_of% v.left_naturality, V.map_exchange, Category.assoc]
  rfl

end CatLib.BalancedBifunctor
