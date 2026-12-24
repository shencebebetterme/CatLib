/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:48:31 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.ComparisonMap
public import CatLib.CategoryTheory.Homological.Bar.FreeCycles

/-! # Resolution independence for both variances of coefficients

Any two resolutions of isomorphic objects are homotopy equivalent.
Applying any additive functor, covariant or contravariant, therefore
gives the same homology or cohomology (GHS Theorem 2.13).
-/

@[expose] public section
noncomputable section
namespace CatLib.Augmented
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [Preadditive C] {T : Comonad C}
  {P Q : Augmented C}

open HomologicalComplex

/-- Chains with covariant coefficients. -/
abbrev withCoefficients (P : Augmented C) {D : Type*} [Category* D] [Preadditive D]
    (E : C ⥤ D) [E.Additive] : ChainComplex D ℕ :=
  (E.mapHomologicalComplex _).obj P.chains

/-- Cochains with contravariant coefficients. -/
abbrev withCoefficientsOp (P : Augmented C) {D : Type*} [Category* D] [Preadditive D]
    (F : Cᵒᵖ ⥤ D) [F.Additive] : CochainComplex D ℕ :=
  (F.mapHomologicalComplex _).obj P.chains.op

namespace ComonadResolves
variable (r : P.ComonadResolves T) (s : Q.ComonadResolves T)

/-- A chosen comparison map over `f`. -/
def lift (f : P.obj 0 ⟶ Q.obj 0) : P.chains ⟶ Q.chains :=
  (s.toExactFor.exists_map r.projective f).choose

@[reassoc] theorem lift_zero (f : P.obj 0 ⟶ Q.obj 0) :
    (r.lift s f).f 0 ≫ Q.d 0 = P.d 0 ≫ f :=
  (s.toExactFor.exists_map r.projective f).choose_spec

/-- The composites over inverse isomorphisms are homotopic to the identity. -/
def liftInverse (e : P.obj 0 ≅ Q.obj 0) :
    Homotopy (r.lift s e.hom ≫ s.lift r e.inv) (𝟙 P.chains) :=
  Classical.choice (r.toExactFor.homotopic r.projective (by
    dsimp only [comp_f, id_f]
    rw [assoc, lift_zero, lift_zero_assoc, e.hom_inv_id, comp_id, id_comp]))

def homotopyEquiv (e : P.obj 0 ≅ Q.obj 0) : HomotopyEquiv P.chains Q.chains where
  hom := r.lift s e.hom
  inv := s.lift r e.inv
  homotopyHomInvId := r.liftInverse s e
  homotopyInvHomId := s.liftInverse r e.symm

/-- The same equivalence for the opposite complexes. -/
def homotopyEquivOp (e : P.obj 0 ≅ Q.obj 0) : HomotopyEquiv Q.chains.op P.chains.op where
  hom := (opFunctor C _).map (r.lift s e.hom).op
  inv := (opFunctor C _).map (s.lift r e.inv).op
  homotopyHomInvId := (s.liftInverse r e.symm).op
  homotopyInvHomId := (r.liftInverse s e).op

variable {D : Type*} [Category* D] [Abelian D]

def homologyIso (e : P.obj 0 ≅ Q.obj 0) (E : C ⥤ D) [E.Additive] (n : ℕ) :
    (P.withCoefficients E).homology n ≅ (Q.withCoefficients E).homology n :=
  (E.mapHomotopyEquiv (r.homotopyEquiv s e)).toHomologyIso n

def cohomologyIso (e : P.obj 0 ≅ Q.obj 0) (F : Cᵒᵖ ⥤ D) [F.Additive] (n : ℕ) :
    (Q.withCoefficientsOp F).homology n ≅ (P.withCoefficientsOp F).homology n :=
  (F.mapHomotopyEquiv (r.homotopyEquivOp s e)).toHomologyIso n

end ComonadResolves

end CatLib.Augmented
