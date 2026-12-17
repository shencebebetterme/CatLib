/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:33:14 +08:00
-/
module

public import CatLib.TensorCategory.Module.TripleCrossing
public import CatLib.TensorCategory.Module.OuterContractions

/-! # Reassociation and contractions

An isomorphism `α : V(U(m,n),p) ≅ S(m,W(n,p))` commuting with both
outer actions and both balancings also commutes with arbitrary maps
after an outer action, and with contractions through either interior
action. These identities hold for balanced functors before imposing any
universal property on the products.

See Douglas, Schommer-Pries and Snyder, *The balanced tensor product of
module categories*, §3, for balancing of bifunctors.
-/

@[expose] public section
namespace CatLib.BalancedBifunctor.IsReassociation
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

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
include h

/-- Intertwine the left lineators followed by a map `A · m ⟶ m'`. -/
@[reassoc] theorem left_map (A : C) {m m' : M} (n : N) (p : P) (f : A ⊙ₗ m ⟶ m') :
    (v.leftIso A (mn m n) p).hom ≫ (V.first p).map (u.leftIso A m n).hom ≫
        (V.first p).map ((U.first n).map f) ≫ α.hom.app (m',n,p) =
      A ⊴ₗ α.hom.app (m,n,p) ≫ (s.leftIso A m (np n p)).hom ≫
        (S.first (np n p)).map f := by
  erw [triple_naturality_first α, reassoc_of% h.left]

/-- Intertwine the right lineators followed by a map `p · A ⟶ p'`. -/
@[reassoc] theorem right_map (A : K) (m : M) (n : N) {p p' : P} (f : p ⊙ᵣ A ⟶ p') :
    (v.rightIso (mn m n) p A).hom ≫ (V.second (mn m n)).map f ≫ α.hom.app (m,n,p') =
      α.hom.app (m,n,p) ⊵ᵣ A ≫ (s.rightIso m (np n p) A).hom ≫
        (S.second m).map (w.rightIso n p A).hom ≫ (S.second m).map ((W.second n).map f) := by
  erw [triple_naturality_last α, reassoc_of% h.right]
  rfl

/-- Contract `m₀ ⟶ m · d` against `d · n ⟶ n'` through the first balancing. -/
@[reassoc] theorem contract₁ (d : D) (p : P) {m₀ m : M} {n n' : N}
    (f : m₀ ⟶ m ⊙ᵣ d) (g : d ⊙ₗ n ⟶ n') :
    (V.first p).map (U.contract d f g) ≫ α.hom.app (m,n',p) =
      α.hom.app (m₀,n,p) ≫ S.contract d f ((w.leftIso d n p).hom ≫ (W.first p).map g) := by
  simp only [contract_eq, Functor.map_comp, Category.assoc]
  erw [triple_naturality_middle α, reassoc_of% h.balance₁, triple_naturality_first_assoc α]
  rfl

/-- Contract `n₀ ⟶ n · d` against `d · p ⟶ p'` through the second balancing. -/
@[reassoc] theorem contract₂ (d : E) (m : M) {n₀ n : N} {p p' : P}
    (f : n₀ ⟶ n ⊙ᵣ d) (g : d ⊙ₗ p ⟶ p') :
    V.contract d ((U.second m).map f ≫ (u.rightIso m n d).inv) g ≫ α.hom.app (m,n,p') =
      α.hom.app (m,n₀,p) ≫ (S.second m).map (W.contract d f g) := by
  simp only [contract_eq, Functor.map_comp, Category.assoc]
  erw [triple_naturality_last α, reassoc_of% h.balance₂, triple_naturality_middle_assoc α]
  rfl

end CatLib.BalancedBifunctor.IsReassociation
