/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:04:31 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.TwistedSubgroup
public import CatLib.TensorCategory.Module.FiberDual.SimpleConvolution
public import CatLib.TensorCategory.Center.FiniteFullCenter
public import CatLib.TensorCategory.Factorization.ExtensionPartner

/-! # The exact module category of equivariant twisted sheaves -/

@[expose] public section
noncomputable section
namespace CatLib.CoordinateCocycle.Trivialization
open CategoryTheory Limits MonoidalCategory MonObj FiniteModuleRep TensorProduct QuasiBialgebra
open FiniteTensorCategory RelativeSequence
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4600
universe u
variable {k A B : Type u} [Field k] [CommRing A] [CommRing B]
    [HopfAlgebra k A] [HopfAlgebra k B] [FiniteDimensional k A] [FiniteDimensional k B]
    {ω : CoordinateCocycle k A} {f : A →ₐc[k] B} (t : ω.Trivialization f)
    [IsAlgClosed k] (hf : Function.Surjective f)

attribute [-instance] FiniteModuleRep.instMonoidalCategory

include hf in
theorem simple_regular :
    letI := ω.sheaves
    letI := ω.sheaves.monoidalPreadditive
    letI := ω.sheaves.rigid
    Simple (RightModules.regular t.algebra.X) := by
  let := ω.sheaves
  let := ω.sheaves.monoidalPreadditive
  let := ω.sheaves.rigid
  let := Standard.tensor k B
  let := t.monoidal
  let := t.tensor
  let : (restrict k f.toAlgHom).Full := FiniteModuleRep.restrict_full k f.toAlgHom hf
  let := Standard.simple_convolution k B
  exact RightModules.simple_map_regular k (restrict k f.toAlgHom) (Standard.convolution k B).X

local notation "S" => FiniteModuleRep k A
local notation "M" => RightModules t.algebra.X

include hf in
/-- Basak–Gelaki §2.4. No reducedness, separability or restriction on
the characteristic is required for M(H,ψ). -/
theorem module_properties :
    letI := ω.sheaves
    letI := ω.sheaves.monoidalPreadditive
    letI := ω.sheaves.rigid
    letI := RightModules.finiteAbelian_of_preservesFiniteColimits k t.algebra.X
    letI := Bimodule.linearModuleCategory k t.algebra
    IsExactModuleAction (S) (M) ∧ IsIndecomposableModuleCategory k (S) (M) ∧
      TransitiveAction (S) (M) ∧ ∃ m : (M), ¬ IsZero m := by
  let := ω.sheaves
  let := ω.sheaves.monoidalPreadditive
  let := ω.sheaves.rigid
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k t.algebra.X
  let := Bimodule.linearModuleCategory k t.algebra
  let := t.simple_regular hf
  let := RightModules.simple_bimodule k t.algebra
  have ex := Bimodule.exact_of_simple k t.algebra
  have ind := (FullCenter.indecomposable_of_simple k t.algebra).1
  exact ⟨ex, ind, ind.transitive k ex, RightModules.regular t.algebra.X, Simple.not_isZero _⟩

include hf in
/-- The tensor category dual at M(H,ψ), in composition order. -/
@[instance_reducible] def dual :
    letI := ω.sheaves
    letI := ω.sheaves.monoidalPreadditive
    letI := ω.sheaves.rigid
    FiniteTensorCategory k (DualModuleCategory (S) (M) k) := by
  let := ω.sheaves
  let := ω.sheaves.monoidalPreadditive
  let := ω.sheaves.rigid
  let := t.simple_regular hf
  let := RightModules.simple_bimodule k t.algebra
  exact Bimodule.finiteTensorOfSimple k t.algebra

end CatLib.CoordinateCocycle.Trivialization
