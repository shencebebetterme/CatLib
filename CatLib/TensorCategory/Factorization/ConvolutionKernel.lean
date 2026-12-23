/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 22:34:17 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.FixedKernel
public import CatLib.TensorCategory.Factorization.SubgroupExtension
public import CatLib.HopfAlgebra.FiniteModuleRep.Opposite

/-! # Extensions with a mixed module over representations of the dual Hopf algebra -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep.Standard
open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open RelativeSequence FiniteTensorCategory
open scoped RingTheory.LinearMap CatLib.FiniteVectorSpaces
attribute [local instance] Abelian.hasFiniteBiproducts FiniteTensorCategory.reverseTensor
attribute [local instance] RightExactModuleFunctor.abelian Bimodule.linearModuleCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4600
set_option quotPrecheck false
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    [IsAlgClosed k]
local notation "R" => FiniteModuleRep k H
local notation "Hdual" => WithConv (Module.Dual k H)
local notation "K" => FiniteModuleRep k (Hdual)
local notation "M" => (fiber k H).Vec
local notation "N" => RightModules (convolution k H).X
attribute [local instance] QuantumDouble.dualHopfAlgebra finDual dualCop tensor dualTensor

/-- The standard module over representations of H implements the
Morita equivalence with representations of the convolution dual. -/
def fiberMorita : MoritaDualEquivalence (C:=(R)) (D:=(K)) k (M) := by
  let b := model k H
  let := b.monoidal
  let := b.additive
  let := b.linear
  let e := (cooppositeEquivalence k (Hdual)).symm
  let : e.functor.Monoidal := (cooppositeEquivalence k (Hdual)).inverseMonoidal
  let : e.functor.Linear k := CategoryTheory.Equivalence.inverseLinear k (cooppositeEquivalence k (Hdual))
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  refine { equiv := e.trans b.equiv
           monoidal := inferInstanceAs (e.functor ⋙ b.equiv.functor).Monoidal
           linear := ?_ }
  intro X Y r f g l
  change (b.equiv.functor.map (e.functor.map (r • f.mop + g.mop))).unmop.hom.hom.app l = _
  rw [Functor.map_add,Functor.map_smul,Functor.map_add,Functor.map_smul]
  rfl

/-- Use right modules over H* instead of vector spaces in this witness. -/
def convolutionMorita : MoritaDualEquivalence (C:=(R)) (D:=(K)) k (N) := by
  let e := convolutionPresentation k H
  let : e.toFunctor.Linear k := ModuleFunctor.linearOfAction k e.toModuleFunctor
  exact (fiberMorita k H).transport e

local instance : RigidCategory (R) := (tensor k H).rigid
local instance : MonoidalPreadditive (R) := (tensor k H).monoidalPreadditive

variable (B : Mon (FiniteModuleRep k H))
local notation "L" => RightModules B.X
local notation "U" => LeftActionModules (L) (convolution k H).X
local notation "E" => RightExactModuleFunctor (R) (N) (L) k

/-- The fixed kernel is Rep(H*). Its action on H*-B bimodules is
transported from precomposition along the specified Morita equivalence. -/
def MixedFactors : Prop :=
  letI := RightModules.finiteAbelian_of_preservesFiniteColimits k (convolution k H).X
  letI := RightModules.finiteAbelian_of_preservesFiniteColimits k B.X
  letI := Bimodule.linearModuleCategory k B
  letI := Bimodule.linearModuleCategory k (convolution k H)
  letI := RightExactModuleFunctor.finiteBimodules k (convolution k H) B
  letI := RestrictAction.action (convolutionMorita k H).reverseEquivalence.functor (E)
  letI := LinearAction.along (K) (RightExactModuleFunctor.evaluate k (convolution k H) B).symm
  ∃ (Q : Type (u+1)) (_ : Category.{u} Q) (_ : FiniteTensorCategory k Q)
    (_ : DualModel k (R) (L) Q) (lin : LinearModuleCategory (K) (U) k),
      letI := lin
      IsExactModuleAction (K) (U) ∧ IsIndecomposableModuleCategory k (K) (U) ∧
      (∃ x : (U), ¬ IsZero x) ∧ DualModel.Factors k (K) (U) Q

theorem mixed_factors [Simple (RightModules.regular B.X)] : MixedFactors k H B := by
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k (convolution k H).X
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k B.X
  let := Bimodule.linearModuleCategory k B
  let := Bimodule.linearModuleCategory k (convolution k H)
  let := RightExactModuleFunctor.finiteBimodules k (convolution k H) B
  let := simple_convolution k H
  let := RightModules.simple_bimodule k (convolution k H)
  let := RightModules.simple_bimodule k B
  have en := Bimodule.exact_of_simple k (convolution k H)
  have ew := Bimodule.exact_of_simple k B
  have nn : ∃ n : (N), ¬ IsZero n := ⟨RightModules.regular (convolution k H).X,Simple.not_isZero _⟩
  have nw : ∃ n : (L), ¬ IsZero n := ⟨RightModules.regular B.X,Simple.not_isZero _⟩
  obtain ⟨Q,_,_,a,_⟩ := DualModel.exists_evaluation ew (FullCenter.indecomposable_of_simple k B).1 nw
  exact ⟨Q,inferInstance,inferInstance,a,DualModel.fixed_kernel (convolutionMorita k H) a
    (RightExactModuleFunctor.evaluate k (convolution k H) B) en nn ew⟩

end CatLib.FiniteModuleRep.Standard

namespace CatLib.CoordinateCocycle.Trivialization
open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open RelativeSequence FiniteTensorCategory FiniteModuleRep
attribute [local instance] Abelian.hasFiniteBiproducts FiniteTensorCategory.reverseTensor
attribute [local instance] Bimodule.linearModuleCategory
attribute [-instance] FiniteModuleRep.instMonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4600
universe u
variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [CommRing B]
    [HopfAlgebra k A] [HopfAlgebra k B] [FiniteDimensional k A] [FiniteDimensional k B]
    {ω : CoordinateCocycle k A} {f : A →ₐc[k] B} (t : ω.Trivialization f)

/-- Basak–Gelaki Example 6.2(2), allowing any finite tensor quotient. -/
theorem sheaf_kernel (hf : Function.Surjective f) :
    letI := ω.sheaves
    letI := ω.sheaves.monoidalPreadditive
    letI := ω.sheaves.rigid
    letI := RightModules.finiteAbelian_of_preservesFiniteColimits k t.algebra.X
    letI := Bimodule.linearModuleCategory k t.algebra
    ∃ (Q : Type (u+1)) (_ : Category.{u} Q) (_ : FiniteTensorCategory k Q),
      DualModel.Factors k (FiniteModuleRep k A) (RightModules t.algebra.X) Q := by
  let := ω.sheaves
  let := ω.sheaves.monoidalPreadditive
  let := ω.sheaves.rigid
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k t.algebra.X
  let := Bimodule.linearModuleCategory k t.algebra
  obtain ⟨ex,ind,tr,nz⟩ := t.module_properties hf
  obtain ⟨Q,_,_,d,_⟩ := DualModel.exists_evaluation ex ind nz
  exact ⟨Q,inferInstance,inferInstance,DualModel.factors_of_model d tr nz⟩

end CatLib.CoordinateCocycle.Trivialization
