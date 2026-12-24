/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:13:35 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Resolution

/-! # Cochain maps for the two coefficients of the bar construction
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe v
variable {C : Type*} [Category.{v} C] [Preadditive C] {G : C ⥤ C} (ε : G ⟶ 𝟭 C)
  (k : Type*) [CommRing k] [Linear k C]

variable {A A' B B' : C}

/-- Pull back in the resolved object and push forward in the target. -/
def mapCoefficients (a : A' ⟶ A) (b : B ⟶ B') :
    complex ε A k B ⟶ complex ε A' k B' where
  f n := ModuleCat.ofHom ((Linear.rightComp k _ b).comp
    (Linear.leftComp k B ((power G (n+1)).map a)))
  comm' i j hij := by
    change i+1 = j at hij
    subst j
    simp only [complex, Augmented.complex, CochainComplex.of_d]
    ext t
    change d ε (i+1) A' ≫ ((power G (i+1)).map a ≫ t) ≫ b =
      ((power G (i+2)).map a ≫ d ε (i+1) A ≫ t) ≫ b
    erw [natural_assoc ε (i+1) a]
    simp only [assoc]

theorem mapCoefficients_apply (a : A' ⟶ A) (b : B ⟶ B') (n : ℕ)
    (t : term G (n+1) A ⟶ B) :
    (mapCoefficients ε k a b).f n t = ((power G (n+1)).map a ≫ t) ≫ b := rfl

open Opposite

/-- The bar cochain complex as a bifunctor of its two arguments. -/
def bifunctor : Cᵒᵖ × C ⥤ CochainComplex (ModuleCat.{v} k) ℕ where
  obj X := complex ε X.1.unop k X.2
  map f := mapCoefficients ε k f.1.unop f.2
  map_id X := by
    ext n t
    change ((power G (n+1)).map (𝟙 X.1.unop) ≫ t) ≫ 𝟙 X.2 = t
    rw [CategoryTheory.Functor.map_id, id_comp, comp_id]
  map_comp {X Y Z} f g := by
    ext n t
    change ((power G (n+1)).map (g.1.unop ≫ f.1.unop) ≫ t) ≫ (f.2 ≫ g.2) =
      ((power G (n+1)).map g.1.unop ≫ (((power G (n+1)).map f.1.unop ≫ t) ≫ f.2)) ≫ g.2
    simp only [CategoryTheory.Functor.map_comp, assoc]

end CatLib.Bar
