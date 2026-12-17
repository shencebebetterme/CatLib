/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:00:23 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Module.Comparison
public import CatLib.TwoCategory.TwoVect.Module.Induced
public import CatLib.TwoCategory.TwoVect.Algebra.Basic

/-! # Left modules in 2Vect and ordinary module categories

The 1-cells are right exact linear functors with coherent lineators
on pure tensors. The 2-cells are transformations commuting with these
lineators. In this presentation restriction to pure tensors is literally
the identity on each hom category. The object part of the biequivalence
requires the Deligne extension and the module equivalence after restriction.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] (A : TwoVect.{u,u+1} k)

namespace InternalModule
variable [MonoidalCategory A.carrier]

/-- The bicategory of module objects, with the coherence of morphisms
written on pure tensors. -/
instance bicategory : Bicategory (InternalModule A) :=
  inducedBicategory (external (A := A))

/-- Restrict each action to pure tensors. -/
def restrict : StrictPseudofunctor (InternalModule A) (ModCat.{u,u+1} k A.carrier) :=
  inducedProjection (external (A := A))

/-- Restriction is locally the identity and essentially surjective by
the Deligne extension of every linear module action. -/
theorem restrict_isBiequivalence : IsBiequivalence (restrict A).toPseudofunctor where
  onHom P Q := inferInstanceAs (𝟭 (P.external ⟶ Q.external)).IsEquivalence
  onObjects N := ⟨internalize N, ⟨externalInternalize N⟩⟩

/-- The comparison for a fixed monoidal finite semisimple linear category. -/
def biequivalence : Biequivalence (InternalModule A) (ModCat.{u,u+1} k A.carrier) :=
  ⟨(restrict A).toPseudofunctor, restrict_isBiequivalence A⟩

/-- The underlying 2-vector space and the linear functors and transformations
between them form a strict forgetful pseudofunctor. -/
def forget : StrictPseudofunctor (InternalModule A) (TwoVect.{u,u+1} k) :=
  (restrict A).comp (ModCat.forgetAction k A.carrier)

end InternalModule

namespace Algebra
variable {A}

/-- Left modules over the actual algebra object `R`, with constraints
evaluated on the pure products and unit specified by `R`. -/
abbrev LeftModules (R : Algebra A) := letI := R.monoidal; InternalModule A

/-- Internal modules over an algebra in 2Vect correspond to ordinary
module categories for its induced monoidal category. -/
def moduleBiequivalence (R : Algebra A) :
    letI := R.monoidal
    Biequivalence R.LeftModules (ModCat.{u,u+1} k A.carrier) :=
  letI := R.monoidal
  InternalModule.biequivalence A

end Algebra
end CatLib.TwoCategory.TwoVect
