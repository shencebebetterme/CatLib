/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:49:18 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.ComonadComparison

/-! # The two variables of bar homology and cohomology

GHS Definition 2.9. We allow arbitrary additive coefficients in an
abelian category, including non-representable functors.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C]
  {G : C ⥤ C} (ε : G ⟶ 𝟭 C)
open HomologicalComplex

/-- The unaugmented bar resolution as a functor in its argument. -/
def chainFunctor : C ⥤ ChainComplex C ℕ where
  obj X := (augmented ε X).chains
  map f := ChainComplex.ofHom (fun n => (power G (n+1)).map f) (fun n => by
    rw [Augmented.chains_d, Augmented.chains_d]
    exact natural ε (n+1) f)
  map_id X := by
    ext n
    exact (power G (n+1)).map_id X
  map_comp f g := by
    ext n
    exact (power G (n+1)).map_comp f g

section
variable (C D) [Preadditive D] {ι : Type*} (c : ComplexShape ι)

/-- Apply any additive functor to a complex, naturally in the functor. -/
def applyCoefficients : (C ⥤+ D) ⥤ HomologicalComplex C c ⥤ HomologicalComplex D c where
  obj E := E.1.mapHomologicalComplex c
  map u := u.hom.mapHomologicalComplex c
  map_id _ := NatTrans.mapHomologicalComplex_id _ _
  map_comp _ _ := NatTrans.mapHomologicalComplex_comp _ _ _

end

variable (D) [Abelian D]

def homologyFunctor (n : ℕ) : (C ⥤+ D) ⥤ C ⥤ D :=
  applyCoefficients C D (ComplexShape.down ℕ) ⋙
    (Functor.whiskeringLeft _ _ _).obj (chainFunctor ε) ⋙
    (Functor.whiskeringRight _ _ _).obj (HomologicalComplex.homologyFunctor _ _ n)

def cohomologyFunctor (n : ℕ) : (Cᵒᵖ ⥤+ D) ⥤ Cᵒᵖ ⥤ D :=
  applyCoefficients Cᵒᵖ D (ComplexShape.down ℕ).symm ⋙
    (Functor.whiskeringLeft _ _ _).obj ((chainFunctor ε).op ⋙ opFunctor _ _) ⋙
    (Functor.whiskeringRight _ _ _).obj (HomologicalComplex.homologyFunctor _ _ n)

variable {D} {T : Comonad C} {P : Augmented C}

/-- Compute the value on any resolution, functorial coefficients form. -/
def homologyComparison (r : P.ComonadResolves T) (E : C ⥤ D) [E.Additive] (n : ℕ) :
    (P.withCoefficients E).homology n ≅
      ((homologyFunctor D T.ε n).obj (AdditiveFunctor.of E)).obj (P.obj 0) :=
  r.homologyIso (comonadResolves T (P.obj 0)) (Iso.refl _) E n

def cohomologyComparison (r : P.ComonadResolves T) (F : Cᵒᵖ ⥤ D) [F.Additive] (n : ℕ) :
    (P.withCoefficientsOp F).homology n ≅
      ((cohomologyFunctor D T.ε n).obj (AdditiveFunctor.of F)).obj (Opposite.op (P.obj 0)) :=
  (comonadResolves T (P.obj 0)).cohomologyIso r (Iso.refl _) F n

end CatLib.Bar
