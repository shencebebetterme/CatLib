/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:33:15 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Multifunctor

/-! # Coherence on the image of a functor

Given a tensor comparison and natural associativity and unit constraints
on a target bifunctor, the monoidal functor diagrams imply the pentagon
and triangle on objects in the image. No monoidal structure on the target
is assumed. This is the calculation on exterior products in EGNO 4.6.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.ExteriorCoherence
open CategoryTheory Functor MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {V P : Type*} [Category* V] [MonoidalCategory V] [Category* P]
    (J : V ⥤ P) (M : P ⥤ P ⥤ P)
    (μ : (((whiskeringLeft₂ P).obj J).obj J).obj M ≅ curriedTensorPost J)
    (a : bifunctorComp₁₂ M M ≅ bifunctorComp₂₃ M M)

local notation "L" => M.obj
local notation "R" => M.flip.obj
local notation "A" => fun x y z => NatTrans.app (NatTrans.app (a.hom.app x) y) z
local notation "m" => fun x y => NatTrans.app (μ.hom.app x) y
local notation "j" => J.obj

@[reassoc] theorem natural_left (x : V) {y y' : V} (f : y ⟶ y') :
    (L (j x)).map (J.map f) ≫ m x y' = m x y ≫ J.map (x ◁ f) :=
  (μ.hom.app x).naturality f

@[reassoc] theorem natural_right {x x' : V} (f : x ⟶ x') (y : V) :
    (R (j y)).map (J.map f) ≫ m x' y = m x y ≫ J.map (f ▷ y) :=
  NatTrans.congr_app (μ.hom.naturality f) y

@[reassoc] theorem natural₁ {x x' : P} (f : x ⟶ x') (y z : P) :
    (R z).map ((R y).map f) ≫ A x' y z = A x y z ≫ (R ((L y).obj z)).map f :=
  NatTrans.congr_app (NatTrans.congr_app (a.hom.naturality f) y) z

@[reassoc] theorem natural₂ (x : P) {y y' : P} (f : y ⟶ y') (z : P) :
    (R z).map ((L x).map f) ≫ A x y' z = A x y z ≫ (L x).map ((R z).map f) :=
  NatTrans.congr_app ((a.hom.app x).naturality f) z

@[reassoc] theorem natural₃ (x y : P) {z z' : P} (f : z ⟶ z') :
    (L ((L x).obj y)).map f ≫ A x y z' = A x y z ≫ (L x).map ((L y).map f) :=
  ((a.hom.app x).app y).naturality f

@[reassoc] theorem exchange {x x' y y' : P} (f : x ⟶ x') (g : y ⟶ y') :
    (L x).map g ≫ (R y').map f = (R y).map f ≫ (L x').map g :=
  (M.map f).naturality g

/-- The associativity comparison for J, stated before the target coherence is known. -/
def Compatible : Prop := ∀ x y z,
    A (j x) (j y) (j z) ≫ (L (j x)).map (m y z) ≫ m x (y ⊗ z) =
      (R (j z)).map (m x y) ≫ m (x ⊗ y) z ≫ J.map (α_ x y z).hom

variable (h : Compatible J M μ a)

include h in
@[reassoc] theorem compare (x y z : V) :
    A (j x) (j y) (j z) ≫ (L (j x)).map (m y z) ≫ m x (y ⊗ z) =
      (R (j z)).map (m x y) ≫ m (x ⊗ y) z ≫ J.map (α_ x y z).hom := h x y z

include h in
/-- Compare the two paths after mapping the terminal object into the image of J. -/
theorem pentagon (x y z w : V) :
    (R (j w)).map (A (j x) (j y) (j z)) ≫ A (j x) ((L (j y)).obj (j z)) (j w) ≫
      (L (j x)).map (A (j y) (j z) (j w)) =
    A ((L (j x)).obj (j y)) (j z) (j w) ≫ A (j x) (j y) ((L (j z)).obj (j w)) := by
  dsimp only
  apply (cancel_mono ((L (j x)).map ((L (j y)).map (m z w)) ≫
    (L (j x)).map (m y (z ⊗ w)) ≫ m x (y ⊗ (z ⊗ w)))).mp
  simp only [Category.assoc]
  erw [← natural₃_assoc M a, compare J M μ a h x y (z ⊗ w),
    exchange_assoc, ← natural₁_assoc, compare_assoc J M μ a h (x ⊗ y) z w]
  erw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, compare J M μ a h y z w,
    Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    natural_left, ← natural₂_assoc, compare_assoc J M μ a h x (y ⊗ z) w]
  erw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, compare J M μ a h x y z,
    Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, natural_right_assoc]
  erw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, MonoidalCategory.pentagon]
  rfl

include h in
/-- The unit comparison is the identity on J(𝟙). -/
theorem triangle (x y : V) :
    A (j x) (j (𝟙_ V)) (j y) ≫ (L (j x)).map (m (𝟙_ V) y ≫ J.map (λ_ y).hom) =
      (R (j y)).map (m x (𝟙_ V) ≫ J.map (ρ_ x).hom) := by
  dsimp only
  apply (cancel_mono (m x y)).mp
  erw [Functor.map_comp, Category.assoc, Category.assoc, natural_left, compare_assoc J M μ a h,
    Functor.map_comp, Category.assoc, natural_right, ← Functor.map_comp, MonoidalCategory.triangle]
  rfl

end CatLib.ExteriorCoherence
