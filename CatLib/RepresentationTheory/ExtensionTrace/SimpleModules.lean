/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 15:27:57 +08:00
-/
module

public import CatLib.RepresentationTheory.ExtensionTrace.Section
public import CatLib.RepresentationTheory.ExtensionTrace.Density
public import CatLib.CategoryTheory.FGModuleSimple
public import CatLib.HopfAlgebra.FiniteTakeuchi

/-! # Shimizu's trace map and the second layer for any finite-dimensional algebra -/

@[expose] public section
noncomputable section
namespace CatLib.ExtensionTrace
open CategoryTheory
open scoped Classical
attribute [local instance] RestrictScalars.moduleOrig
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A]
abbrev Irr (A : Type u) [Ring A] := SimpleClass (FGModuleCat.{u} A)

variable {A}
abbrev simpleSpace (i : Irr A) := RestrictScalars k A i.rep

abbrev action (i : Irr A) : A →ₐ[k] Module.End k (simpleSpace k i) :=
  Algebra.lsmul k k (simpleSpace k i)

local instance simple (i : Irr A) : IsSimpleModule A (simpleSpace k i) :=
  (FGModuleCat.simple_iff_isSimpleModule i.rep).mp inferInstance

local instance nonzero (i : Irr A) : Nontrivial (simpleSpace k i) :=
  IsSimpleModule.nontrivial A _

theorem radical_iff (a : A) : a ∈ Ring.jacobson A ↔ ∀ i : Irr A, action k i a = 0 := by
  constructor
  · intro ha i
    exact LinearMap.ext (Module.mem_annihilator.mp
      (IsSemisimpleModule.jacobson_le_annihilator A (simpleSpace k i) ha))
  intro h
  rw [Ring.jacobson_eq_sInf_isMaximal,Submodule.mem_sInf]
  intro J hJ
  let X := FGModuleCat.of A (A ⧸ J)
  have : IsSimpleModule A X := isSimpleModule_iff_isCoatom.mpr (show Ideal.IsMaximal J from hJ).1
  have : Simple X := (FGModuleCat.simple_iff_isSimpleModule X).mpr this
  let i := SimpleClass.of X
  let e : i.rep ≃ₗ[A] X := FGModuleCat.isoToLinearEquiv (SimpleClass.repOfIso X)
  have z (x : X) : a • x = 0 := by
    obtain ⟨v,rfl⟩ := e.surjective x
    rw [← map_smul,show a • v = 0 from LinearMap.congr_fun (h i) v,map_zero]
  have t : a • J.mkQ 1 = 0 := z _
  rw [← map_smul,smul_eq_mul,mul_one] at t
  exact (Submodule.Quotient.mk_eq_zero J).mp t

variable (A) [FiniteDimensional k A] [IsAlgClosed k]

local instance finiteSpace (i : Irr A) : FiniteDimensional k (simpleSpace k i) := by
  let : Module.Finite A (simpleSpace k i) := inferInstanceAs (Module.Finite A i.rep)
  exact Module.Finite.trans A _

@[instance_reducible] def indices (k A : Type u) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] : Fintype (Irr A) := by
  let := IsNoetherianRing.of_finite k A
  let := finiteAbelian_fgModuleCat k A
  let := FiniteAbelianCategory.finite_simples (k := k) (C := FGModuleCat.{u} A)
  exact Fintype.ofFinite _

def sections : letI := indices k A; Lifts (action k (A := A)) := by
  let := indices k A
  refine Classical.choice (exists_lifts _ ?_ (radical_iff k))
  apply simultaneous k A (simpleSpace k (A := A))
  intro i j e
  have g : i.rep ≃ₗ[A] j.rep := e
  rw [← SimpleClass.of_rep i,← SimpleClass.of_rep j]
  exact SimpleClass.of_eq_iff.mpr ⟨g.toFGModuleCatIso⟩

/-- Theorem 6.11, first assertion. -/
theorem simple_injective (i : Irr A) : Function.Injective (trace (action k i)) :=
  letI := indices k A
  ((sections k A).block i).trace_injective

/-- Theorem 6.11, direct sum with the images of the extension traces.
The quotient used for each extension space is exactly (6.19). -/
def decomposition : (↥(first k A) × (∀ i : Irr A, classes (action k i))) ≃ₗ[k] second k A :=
  letI := indices k A
  (sections k A).decomposition

theorem decomposition_apply (y : first k A) (z : ∀ i : Irr A, classes (action k i)) :
    letI := indices k A
    (decomposition k A (y,z)).val = y.val + ∑ i, trace (action k i) (z i) := rfl

end CatLib.ExtensionTrace
