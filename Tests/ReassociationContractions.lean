/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:33:41 +08:00
-/
import CatLib.TensorCategory.Module.ReassociationContractions

/-! # Contractions across a reassociation of balanced products -/

open CategoryTheory MonoidalCategory CatLib BalancedBifunctor
open scoped MonoidalLeftAction MonoidalRightAction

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

local notation "mn" m:max n:max => U.toFunctor.obj (m,n)
local notation "np" n:max p:max => W.toFunctor.obj (n,p)
variable {u : U.OuterActions C E} {v : V.OuterActions C K}
    {w : W.OuterActions D K} {s : S.OuterActions C K} {α : U.tripleLeft V ≅ W.tripleRight S}
    (h : IsReassociation u v w s α)

include h in
example (A : C) {m m' : M} (n : N) (p : P) (f : A ⊙ₗ m ⟶ m') :
    (v.leftIso A (mn m n) p).hom ≫ (V.first p).map (u.leftIso A m n).hom ≫
        (V.first p).map ((U.first n).map f) ≫ α.hom.app (m',n,p) =
      A ⊴ₗ α.hom.app (m,n,p) ≫ (s.leftIso A m (np n p)).hom ≫ (S.first (np n p)).map f :=
  h.left_map A n p f

include h in
example (A : K) (m : M) (n : N) {p p' : P} (f : p ⊙ᵣ A ⟶ p') :
    (v.rightIso (mn m n) p A).hom ≫ (V.second (mn m n)).map f ≫ α.hom.app (m,n,p') =
      α.hom.app (m,n,p) ⊵ᵣ A ≫ (s.rightIso m (np n p) A).hom ≫
        (S.second m).map (w.rightIso n p A).hom ≫ (S.second m).map ((W.second n).map f) :=
  h.right_map A m n f

include h in
example (d : D) (p : P) {m₀ m : M} {n n' : N}
    (f : m₀ ⟶ m ⊙ᵣ d) (g : d ⊙ₗ n ⟶ n') :
    (V.first p).map (U.contract d f g) ≫ α.hom.app (m,n',p) =
      α.hom.app (m₀,n,p) ≫ S.contract d f ((w.leftIso d n p).hom ≫ (W.first p).map g) :=
  h.contract₁ d p f g

include h in
example (d : E) (m : M) {n₀ n : N} {p p' : P}
    (f : n₀ ⟶ n ⊙ᵣ d) (g : d ⊙ₗ p ⟶ p') :
    V.contract d ((U.second m).map f ≫ (u.rightIso m n d).inv) g ≫ α.hom.app (m,n,p') =
      α.hom.app (m,n₀,p) ≫ (S.second m).map (W.contract d f g) :=
  h.contract₂ d m f g

#print axioms IsReassociation.left_map
#print axioms IsReassociation.right_map
#print axioms IsReassociation.contract₁
#print axioms IsReassociation.contract₂
