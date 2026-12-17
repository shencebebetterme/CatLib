/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 00:18:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiniteTrace
public import CatLib.FusionCategory.Frobenius.FiniteDerived
public import CatLib.FusionCategory.Frobenius.IndBar

/-! # Finiteness over the invariant ring in Proposition 3.1

The action of an invariant lifts naturally to any bimodule resolution.
Use the finite resolution to prove finiteness and the bar resolution
to compute the action on invariant Hochschild chains.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants.IndAlgebra
open CategoryTheory MonoidalCategory Limits Hochschild
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
  (X : C) (p : PivotalStructure C)
local notation "B" => total X
local notation "R" => InvariantAlgebra X
local notation "Reg" => Bimod.regular (Mon.mk (total X))
local notation "D" => Bimod (Mon.mk (total X)) (Mon.mk (total X))
local notation "T" => indTrace p (total X)

attribute [local instance] tensorLeft_isLeftAdjoint_ind tensorRight_isLeftAdjoint_ind
  bimodAbelian Rotation.trace_additive ind_resolutions leftDerived_additive

def scalarChain (K : ChainComplex D ℕ) (r : R) : K ⟶ K where
  f n := leftScalar X (K.X n) r
  comm' i j _ := leftScalar_natural X (K.d i j) r

@[instance_reducible] def derivedModule (n : ℕ) : Module R (derivedTrace p B n) :=
  imageModule X ((T).leftDerived n) Reg

theorem derivedTrace_finite (n : ℕ) :
    letI := derivedModule X p n
    Module.Finite R (derivedTrace p B n) := by
  let := finiteType_invariants_complex X
  let := Algebra.FiniteType.isNoetherianRing ℂ R
  obtain ⟨P, hP⟩ := regular_resolution X
  let := imageModule X T (P.complex.X n)
  let := imageModule X ((T).leftDerived n) Reg
  have : Module.Finite R ((T).obj (P.complex.X n)) := by
    obtain ⟨V,hV⟩ := hP n
    let A (M : D) : Prop := letI := imageModule X T M
                            Module.Finite R ((T).obj M)
    exact (congrArg A hV).mpr (trace_free_finite X V p)
  exact finite_derived R T P n (leftScalar X Reg) (scalarChain X P.complex)
    (fun r => leftScalar_natural X (P.π.f 0) r) (fun _ _ => rfl) (fun _ _ => rfl)

end CatLib.Frobenius.BraidCoinvariants.IndAlgebra
