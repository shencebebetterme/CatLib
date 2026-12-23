/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:09:38 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.SubgroupModule
public import CatLib.TensorCategory.RelativeSequence.MixedModel

/-! # The dual at a pair of twisted subgroup algebras and the extension formula -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open RelativeSequence FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts FiniteTensorCategory.reverseTensor
attribute [local instance] RightExactModuleFunctor.abelian Bimodule.linearModuleCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4600
universe u
namespace RelativeSequence.DualModel
variable (k : Type u) [Field k] [IsAlgClosed k]
    {C : Type (u+1)} [Category.{u} C] [FiniteTensorCategory k C] (A B : Mon C)
local notation "M" => RightModules A.X
local notation "L" => RightModules B.X
local notation "U" => LeftActionModules (L) A.X
local notation "H" => RightExactModuleFunctor C (M) (L) k

/-- The category of A-B bimodules is acted on by the first reverse
dual via precomposition, transported by evaluation at the regular module.
Its own dual is the second dual. Both duals are fixed before the extension. -/
def BimoduleFormula : Prop :=
  letI := RightModules.finiteAbelian_of_preservesFiniteColimits k A.X
  letI := RightModules.finiteAbelian_of_preservesFiniteColimits k B.X
  letI := RightExactModuleFunctor.finiteBimodules k A B
  ∃ (Z Q : Type (u+1)) (_ : Category.{u} Z) (_ : Category.{u} Q)
    (_ : FiniteTensorCategory k Z) (_ : FiniteTensorCategory k Q)
    (b : DualModel k C (M) Z) (_ : DualModel k C (L) Q),
    letI := b.monoidal
    letI := RestrictAction.action (reversedFunctor b.equiv.functor) (H)
    letI := LinearAction.along Zᴹᵒᵖ (RightExactModuleFunctor.evaluate k A B).symm
    ∃ lin : LinearModuleCategory Zᴹᵒᵖ (U) k,
      letI := lin
      IsExactModuleAction Zᴹᵒᵖ (U) ∧ IsIndecomposableModuleCategory k Zᴹᵒᵖ (U) ∧
      (∃ x : (U), ¬ IsZero x) ∧ Nonempty (DualModel k Zᴹᵒᵖ (U) Q) ∧ Factors k Zᴹᵒᵖ (U) Q

theorem bimodule_formula [Simple (RightModules.regular A.X)] [Simple (RightModules.regular B.X)] :
    BimoduleFormula k A B := by
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k A.X
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k B.X
  let := RightExactModuleFunctor.finiteBimodules k A B
  let := RightModules.simple_bimodule k A
  let := RightModules.simple_bimodule k B
  have en := Bimodule.exact_of_simple k A
  have ew := Bimodule.exact_of_simple k B
  have nn : ∃ m : (M), ¬ IsZero m := ⟨RightModules.regular A.X, Simple.not_isZero _⟩
  have nw : ∃ m : (L), ¬ IsZero m := ⟨RightModules.regular B.X, Simple.not_isZero _⟩
  obtain ⟨Z,_,_,b,_⟩ := exists_evaluation en (FullCenter.indecomposable_of_simple k A).1 nn
  obtain ⟨Q,_,_,a,_⟩ := exists_evaluation ew (FullCenter.indecomposable_of_simple k B).1 nw
  let := b.monoidal
  let := RestrictAction.action (reversedFunctor b.equiv.functor) (H)
  let := LinearAction.along Zᴹᵒᵖ (RightExactModuleFunctor.evaluate k A B).symm
  obtain ⟨lin,tr,nz,d⟩ := b.precomposition_model a (RightExactModuleFunctor.evaluate k A B) en nn ew
  exact ⟨Z,Q,inferInstance,inferInstance,inferInstance,inferInstance,b,a,
    lin,ModuleWeight.exact k tr,tr.indecomposable k,nz,d,
    b.precomposition_factors a (RightExactModuleFunctor.evaluate k A B) en nn ew⟩

end RelativeSequence.DualModel

namespace CoordinateCocycle.Trivialization
attribute [-instance] FiniteModuleRep.instMonoidalCategory
variable {k A B D : Type u} [Field k] [IsAlgClosed k] [CommRing A] [CommRing B] [CommRing D]
    [HopfAlgebra k A] [HopfAlgebra k B] [HopfAlgebra k D]
    [FiniteDimensional k A] [FiniteDimensional k B] [FiniteDimensional k D]
    {ω : CoordinateCocycle k A} {f : A →ₐc[k] B} {g : A →ₐc[k] D}

/-- Basak–Gelaki (2.5) and Corollary 6.1 for the actual subgroup algebras.
The quotient may be any finite tensor category. -/
theorem extension_formula (t : ω.Trivialization f) (s : ω.Trivialization g)
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    letI := ω.sheaves
    DualModel.BimoduleFormula k t.algebra s.algebra := by
  let := ω.sheaves
  let := ω.sheaves.monoidalPreadditive
  let := ω.sheaves.rigid
  let := t.simple_regular hf
  let := s.simple_regular hg
  exact DualModel.bimodule_formula k t.algebra s.algebra

end CoordinateCocycle.Trivialization
end CatLib
