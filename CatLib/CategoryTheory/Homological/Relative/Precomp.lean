/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:19:42 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.ConnectingClass
public import CatLib.CategoryTheory.Homological.Bar.Bifunctor
public import CatLib.CategoryTheory.Homological.Bar.Cocycle

/-! # Pullback in bar cohomology
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Bar
open HomologicalComplex

variable {C : Type*} [Category* C] [Preadditive C] {G : C ⥤ C}
  (ε : G ⟶ 𝟭 C) (k : Type*) [CommRing k] [Linear k C]
  {X Y Z : C} (N : C) (f : X ⟶ Y) (n : ℕ)

/-- The pullback in the resolved argument. -/
def precomp : complex ε Y k N ⟶ complex ε X k N where
  f m := ModuleCat.ofHom (Linear.leftComp k N ((power G (m+1)).map f))
  comm' i j hij := by
    change i+1 = j at hij
    subst j
    simp only [complex, Augmented.complex, CochainComplex.of_d]
    ext t
    change d ε (i+1) X ≫ (power G (i+1)).map f ≫ t =
      (power G (i+2)).map f ≫ d ε (i+1) Y ≫ t
    exact (natural_assoc ε (i+1) f t).symm

theorem precomp_eq : precomp ε k N f = mapCoefficients ε k f (𝟙 N) := by
  ext i t
  exact (comp_id _).symm

theorem precomp_apply (t : term G (n+1) Y ⟶ N) :
    (precomp ε k N f).f n t = (power G (n+1)).map f ≫ t := rfl

theorem precomp_precomp (g : Y ⟶ Z) :
    precomp ε k N g ≫ precomp ε k N f = precomp ε k N (f ≫ g) := by
  ext i t
  change (power G (i+1)).map f ≫ (power G (i+1)).map g ≫ t = (power G (i+1)).map (f ≫ g) ≫ t
  rw [CategoryTheory.Functor.map_comp, assoc]

def precompClass : (complex ε Y k N).homology n →ₗ[k] (complex ε X k N).homology n :=
  (homologyMap (precomp ε k N f) n).hom

theorem precompClass_apply (t : (augmented ε Y).cocycles k N n)
    (u : (augmented ε X).cocycles k N n) (h : (power G (n+1)).map f ≫ t.val = u.val) :
    precompClass ε k N f n ((augmented ε Y).classOf k N n t) =
      (augmented ε X).classOf k N n u :=
  CochainOf.map_classOf _ ((augmented ε Y).differential_sq k N)
    _ ((augmented ε X).differential_sq k N) n (precomp ε k N f) t u h

end Bar

end CatLib
