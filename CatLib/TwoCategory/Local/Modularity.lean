/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:09:24 +08:00
-/
module

public import CatLib.TwoCategory.Local.Boundary
public import CatLib.Modular.MugerCriterion

/-! # S-matrix test for the local loops

Over an algebraically closed field of characteristic zero, the
invertibility of the categorical S-matrix of a ribbon fusion category
is equivalent to the local loops at the regular module being Vec.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect.BraidedModCat
open CategoryTheory Bicategory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe v u w t
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]

/-- For a symmetric category every simple object labels a distinct
simple local translation. -/
def symmetricLabels (D : Type u) [Category.{v} D] [MultifusionCategory k D]
    [SymmetricCategory D] : SimpleClass (regular k D ⟶ regular k D) ≃ SimpleClass D :=
  (simpleLoops k D).trans (Equiv.subtypeUnivEquiv fun i Y _ => centralizes_of_symmetric i.rep Y)

variable {C : Type u} [Category.{v} C] [BraidedFusionCategory k C] (r : RibbonStructure C)

/-- The categorical S-matrix detects the vector-space loop category. -/
theorem modular_iff_loopsVec :
    letI := regularSymmetric k C
    r.IsModular k ↔
      Nonempty (LinearBraidedEquivalence k (EndMonoidal (regular k C)) (FGModuleCat.{w} k)) :=
  (r.isModular_iff_isMugerNondegenerate_over k).trans (loopsVec_iff k C).symm

/-- In particular any equivalence of the whole local bicategory with
2Vect forces modularity of every compatible ribbon structure. -/
theorem modular_of_biequivalence
    (e : Biequivalence (BraidedModCat.{v,u} k C) (TwoVect.{w,w+1} k)) : r.IsModular k :=
  (r.isModular_iff_isMugerNondegenerate_over k).mpr (nondegenerate_of_biequivalence e)

end CatLib.TwoCategory.TwoVect.BraidedModCat
