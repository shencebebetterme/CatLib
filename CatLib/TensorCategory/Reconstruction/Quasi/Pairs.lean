/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:41:47 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiGauge
public import CatLib.HopfAlgebra.FiniteModuleRep.TensorCategory
public import CatLib.HopfAlgebra.QuasiRep.RingCategory
public import CatLib.TensorCategory.Reconstruction.Quasi.Comparison
public import CatLib.TensorCategory.Reconstruction.Quasi.Equivalence

/-! # The two sets of classes in EGNO (5.26)

The fiber functor is part of the pair. We forget its chosen comparisons
when testing equivalence. By Exercise 5.12.3, restricting representatives
to normalized comparisons loses no classes.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory

universe w

/-- A finite ring category with a quasi-fiber functor, represented in normalized form. -/
structure QuasiFiberPair (k : Type w) [Field k] where
  C : Type (w + 1)
  [category : Category.{w} C]
  [abelian : Abelian C]
  [linear : Linear k C]
  [finite : FiniteAbelianCategory k C]
  [monoidal : MonoidalCategory C]
  [preadditive : MonoidalPreadditive C]
  [ringCategory : RingCategory k C]
  F : C ⥤ ModuleCat.{w} k
  J : QuasiFiberStructure k F
  normalized : J.IsNormalized

namespace QuasiFiberPair
attribute [instance] category abelian linear finite monoidal preadditive ringCategory
variable {k : Type w} [Field k]

/-- Every choice of comparisons gives a representative with the same underlying functor. -/
def ofQuasiFiber {C : Type (w + 1)} [Category.{w} C] [Abelian C] [Linear k C]
    [FiniteAbelianCategory k C] [MonoidalCategory C] [MonoidalPreadditive C] [RingCategory k C]
    {F : C ⥤ ModuleCat.{w} k} (J : QuasiFiberStructure k F) : QuasiFiberPair k where
  C := C
  F := F
  J := J.normalized
  normalized := J.normalized_isNormalized

instance : Setoid (QuasiFiberPair k) where
  r P Q := QuasiFiberEquivalent k P.F Q.F
  iseqv := ⟨fun P => QuasiFiberEquivalent.refl k P.F, QuasiFiberEquivalent.symm,
    QuasiFiberEquivalent.trans⟩

/-- Monoidal equivalence classes of pairs over vector spaces up to twist. -/
abbrev Classes (k : Type w) [Field k] := Quotient (inferInstance : Setoid (QuasiFiberPair k))

end QuasiFiberPair

/-- Use the universe of the actual endomorphism algebra of a fiber functor. -/
structure FiniteQuasiBialgebra (k : Type w) [Field k] where
  A : Type (w + 1)
  [ring : Ring A]
  [algebra : Algebra k A]
  [finite : FiniteDimensional k A]
  Q : QuasiBialgebra k A

namespace FiniteQuasiBialgebra
attribute [instance] ring algebra finite
variable {k : Type w} [Field k]

/-- A generating step is an isomorphism with a twist of the target.
The equivalence relation allows any chain of isomorphisms and twists. -/
def gauge (A B : FiniteQuasiBialgebra k) : Prop := Nonempty (A.Q.GaugeEquiv B.Q)

instance : Setoid (FiniteQuasiBialgebra k) where
  r := Relation.EqvGen gauge
  iseqv := Relation.EqvGen.is_equivalence _

/-- Finite-dimensional quasi-bialgebras up to twists and algebra isomorphisms. -/
abbrev Classes (k : Type w) [Field k] :=
  Quotient (inferInstance : Setoid (FiniteQuasiBialgebra k))

/-- Finite representations, with associativity given by the action of Φ. -/
def representations (A : FiniteQuasiBialgebra k) : QuasiFiberPair k where
  C := FiniteModuleRep k A.A
  finite := FiniteModuleRep.finiteAbelianOfLarge k A.A
  monoidal := A.Q.monoidalCategory
  preadditive := A.Q.monoidalPreadditive
  ringCategory := A.Q.ringCategory
  F := FiniteModuleRep.forget k A.A
  J := A.Q.quasiFiberStructure
  normalized := A.Q.quasiFiberStructure_isNormalized

end FiniteQuasiBialgebra

namespace QuasiFiberPair
variable {k : Type w} [Field k]

/-- The forward assignment in (5.26). -/
def endQuasiBialgebra (P : QuasiFiberPair k) : FiniteQuasiBialgebra k where
  A := End P.F
  finite := FiberEnd.quasiEnd_finiteDimensional k P.F P.J
  Q := FiberEnd.quasiBialgebra k P.F P.J P.normalized

theorem representations_endQuasiBialgebra (P : QuasiFiberPair k) :
    P.endQuasiBialgebra.representations ≈ P := by
  let := (FiberEnd.quasiBialgebra k P.F P.J P.normalized).monoidalCategory
  exact (FiberEnd.quasiReconstruction k P.F P.J P.normalized).symm

end QuasiFiberPair
end CatLib
