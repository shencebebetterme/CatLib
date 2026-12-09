module

public import CatLib.CategoryTheory.Abelian.Deligne
public import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-! # Balanced bifunctors and the relative Deligne product

A balancing moves an acting object across the two variables. Its unit and
associativity diagrams express coherence with both module actions. The
relative product represents these bifunctors and their balanced transformations.
See Douglas–Schommer-Pries–Snyder, *The balanced tensor product of module
categories*, Definitions 3.1–3.2 (arXiv:1406.4204).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
universe vE uE
variable (C M N E : Type*) [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
  [Category* E] [MonoidalRightAction C M] [MonoidalLeftAction C N]

/-- A bifunctor with coherent comparisons `B(m·x,n) ≅ B(m,x·n)`. -/
structure BalancedBifunctor where
  /-- The functor acts on a pair of objects and a pair of maps. -/
  toFunctor : M × N ⥤ E
  /-- Moving `x` from the right action on `m` to the left action on `n`. -/
  balance (m : M) (x : C) (n : N) :
    toFunctor.obj (m ⊙ᵣ x, n) ≅ toFunctor.obj (m, x ⊙ₗ n)
  naturality {m m' : M} {x x' : C} {n n' : N} (f : m ⟶ m') (g : x ⟶ x') (h : n ⟶ n') :
    toFunctor.map ((f ⊙ᵣₘ g) ×ₘ h) ≫ (balance m' x' n').hom =
      (balance m x n).hom ≫ toFunctor.map (f ×ₘ (g ⊙ₗₘ h))
  /-- Moving `xy` at once agrees with moving `y` and then `x`. -/
  associativity (m : M) (x y : C) (n : N) :
    toFunctor.map ((αᵣ m x y).hom ×ₘ 𝟙 n) ≫ (balance (m ⊙ᵣ x) y n).hom ≫
      (balance m x (y ⊙ₗ n)).hom =
    (balance m (x ⊗ y) n).hom ≫ toFunctor.map (𝟙 m ×ₘ (αₗ x y n).hom)
  /-- Moving the unit agrees with both action unitors. -/
  unit (m : M) (n : N) :
    (balance m (𝟙_ C) n).hom ≫ toFunctor.map (𝟙 m ×ₘ (λₗ[C] n).hom) =
      toFunctor.map ((ρᵣ[C] m).hom ×ₘ 𝟙 n)

namespace BalancedBifunctor
variable {C M N E}

/-- A transformation `a : B → D` commutes with moving every acting object. -/
structure Hom (B D : BalancedBifunctor C M N E) where
  hom : B.toFunctor ⟶ D.toFunctor
  comm (m : M) (x : C) (n : N) :
    (B.balance m x n).hom ≫ hom.app (m,x ⊙ₗ n) =
      hom.app (m ⊙ᵣ x,n) ≫ (D.balance m x n).hom

@[ext] theorem Hom.ext {B D : BalancedBifunctor C M N E} {a b : Hom B D}
    (eq : a.hom = b.hom) : a = b := by cases a; cases b; congr

instance : Category (BalancedBifunctor C M N E) where
  Hom := Hom
  id B := ⟨𝟙 _, by intros; simp⟩
  comp a b := ⟨a.hom ≫ b.hom, by
    intro m x n
    simp only [NatTrans.comp_app, ← Category.assoc, a.comm]
    rw [Category.assoc, b.comm, Category.assoc]⟩

variable {D : Type*} [Category* D]

/-- Postcomposition sends a comparison `b` to `F(b)`. -/
def postcompose (B : BalancedBifunctor C M N E) (F : E ⥤ D) : BalancedBifunctor C M N D where
  toFunctor := B.toFunctor ⋙ F
  balance m x n := F.mapIso (B.balance m x n)
  naturality f g h := by simp only [Functor.comp_map, Functor.mapIso_hom, ← F.map_comp, B.naturality]
  associativity m x y n := by
    simp only [Functor.comp_map, Functor.mapIso_hom, ← F.map_comp, B.associativity]
  unit m n := by simp only [Functor.comp_map, Functor.mapIso_hom, ← F.map_comp, B.unit]

/-- The restriction functor includes all transformations compatible with balancing. -/
def restrict (B : BalancedBifunctor C M N E) (D : Type*) [Category* D] :
    (E ⥤ D) ⥤ BalancedBifunctor C M N D where
  obj := B.postcompose
  map a := ⟨Functor.whiskerLeft B.toFunctor a, fun m x n => a.naturality (B.balance m x n).hom⟩

end BalancedBifunctor

variable (k : Type*) [Field k] [Abelian M] [Abelian N] [Abelian E]
  [Linear k M] [Linear k N] [Linear k E]

/-- Right exactness and linearity are imposed separately on the two variables. -/
def rightExactBalanced : ObjectProperty (BalancedBifunctor C M N E) :=
  fun B => rightExactBilinear k M N E B.toFunctor

/-- Right-exact balanced functors and balance-preserving natural transformations. -/
abbrev RightExactBalancedFunctor := (rightExactBalanced C M N E k).FullSubcategory

variable {C M N} {P : Type*} [Category* P] [Abelian P] [Linear k P]

/-- Restrict a linear right-exact functor along the balanced exterior bifunctor. -/
def relativeDeligneRestriction (B : RightExactBalancedFunctor C M N P k) :
    RightExactLinearFunctor k P E ⥤ RightExactBalancedFunctor C M N E k :=
  (rightExactBalanced C M N E k).lift
    ((rightExactLinear k P E).ι ⋙ B.obj.restrict E) (fun F =>
      ⟨fun n => rightExactLinear_comp k E (F := Prod.sectL M n ⋙ B.obj.toFunctor) (G := F.obj)
          (B.property.1 n) F.property,
       fun m => rightExactLinear_comp k E (F := Prod.sectR m N ⋙ B.obj.toFunctor) (G := F.obj)
          (B.property.2 m) F.property⟩)

/-- A relative Deligne product `M ⊠_C N` represents balanced, separately
right-exact bilinear functors into every linear abelian target. -/
structure RelativeDeligneTensorProduct where
  tensor : RightExactBalancedFunctor C M N P k
  universal (D : Type uE) [Category.{vE} D] [Abelian D] [Linear k D] :
    (relativeDeligneRestriction D k tensor).IsEquivalence

end CatLib
