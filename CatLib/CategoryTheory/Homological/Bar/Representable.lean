/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:54:13 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.ComonadComparison
public import Mathlib.CategoryTheory.Linear.Yoneda

/-! # Representable coefficients in the comparison theorem
-/

@[expose] public section
noncomputable section
namespace CatLib.Augmented
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [Preadditive C] {T : Comonad C}
  {P Q : Augmented C}

variable (k : Type*) [CommRing k] [Linear k C]

/-- The Hom complex is the complex with Yoneda coefficients. -/
def representableIso (P : Augmented C) (Y : C) :
    P.complex k Y ≅ P.withCoefficientsOp ((linearYoneda k C).obj Y) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j h
    change i + 1 = j at h
    subst j
    simp only [complex, withCoefficientsOp, CochainComplex.of_d, Iso.refl_hom, comp_id, id_comp,
      CategoryTheory.Functor.mapHomologicalComplex_obj_d, HomologicalComplex.op_d,
      ChainComplex.of_d]
    rfl)

/-- The comparison is linear over the ground ring in every degree. -/
def ComonadResolves.representableEquiv (r : P.ComonadResolves T) (s : Q.ComonadResolves T)
    (e : P.obj 0 ≅ Q.obj 0) (Y : C) (n : ℕ) :
    (P.complex k Y).homology n ≃ₗ[k] (Q.complex k Y).homology n :=
  ((HomologicalComplex.homologyFunctor _ _ n).mapIso (P.representableIso k Y) ≪≫
    s.cohomologyIso r e.symm ((linearYoneda k C).obj Y) n ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (Q.representableIso k Y).symm).toLinearEquiv

end CatLib.Augmented
