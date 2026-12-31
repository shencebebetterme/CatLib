/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:22:19 +08:00
-/
import integrations.gln.MarkedCongruence
import integrations.gln.CyclicSplitting
import CatLib.FusionCategory.Frobenius.ArithmeticMarkedLine
import integrations.gln.LineExceptions
import Lean.Util.CollectAxioms

/-! # The geometric subgroup and inertia of the special tripod -/

noncomputable section
namespace CatLib.Frobenius.Gln.Tripod
open Function Set PadicSections PadicSections.GrothendieckTeichmullerTheory
open External.Companion External.Companion.Specialization External.Companion.Specialization.Mixed
open External.Companion.Specialization.Mixed.Line
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open PadicSections.G HE HR FunctionFieldLanglands ProductFormulaTraceTheory
open GeometricIndexFinite PadicSections.B
open RatFuncValuations RatFuncLinearPrimes FunctionFieldLFunctionRoots₂
open External.Companion.Weights Module
variable {k : Type} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]

variable {ℓ : ℕ} [Fact ℓ.Prime] {W : ValuationSubring (Cl (RatFunc k))}
    {g : GK (RatFunc k)}
open Rational

include p in
omit [Fact p.Prime] in
theorem finite_scalar (a : Rational.const k) :
    a.val ∈ kSet (K := RatFunc k) p := by
  let L := IntermediateField.adjoin k ({a.val} : Set (Ω k))
  have : FiniteDimensional k L := IntermediateField.adjoin.finiteDimensional
    (mem_algebraicClosure_iff.mp a.property).isIntegral
  have : Finite L := Module.finite_of_finite k
  let _ := Fintype.ofFinite L
  obtain ⟨d,_,e⟩ := FiniteField.card L p
  let z : L := ⟨a.val,IntermediateField.mem_adjoin_simple_self _ _⟩
  exact ⟨d,d.pos,by
    change (L.val z) ^ _ = L.val z
    rw [← e,← map_pow,FiniteField.pow_card]⟩

theorem geo_special :
    (includeGeo k).range = GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK (RatFunc k))) := by
  ext a
  rw [Rational.image,mem_ge]
  constructor
  · intro h
    exact ⟨Subgroup.mem_top _,fun x hx => h ⟨x,SUnitExceptionalSet.algebraicConstant_of_mem_kSet p hx⟩⟩
  exact fun h c => h.2 _ (finite_scalar c)

include p in
theorem scalar_integral (W : ValuationSubring (Cl (RatFunc k))) :
    constants (Rational.const k) W := by
  intro c
  change c.val ∈ W
  by_cases n : c.val = 0
  · exact n.symm ▸ W.zero_mem
  rw [← W.valuation_le_one_iff]
  exact (FamCut.valuation_eq_one_of_mem_constants₂ Fact.out W (finite_scalar (p := p) c) n).le

theorem special_inert (hp : ℓ ≠ p) (ne : W ≠ ⊤) (m : InertAt g W) :
    ∃ d : geometric k, d ∈ Axis.stabilizing
      (External.Companion.Specialization.Mixed.Line.Base (Rational.const k) (coord k)) W ∧
      includeGeo k d = g := by
  have h : IsFunctionFieldCharPrimeToEll ℓ p k (RatFunc k) :=
    ⟨Fact.out,hp,inferInstance,inferInstance,RatFuncLinearPrimes.isFunField⟩
  have t : g ∈ (includeGeo k).range := by
    rw [geo_special (p := p)]
    exact ge_in h ne m (Subgroup.mem_top _)
  obtain ⟨d,rfl⟩ := t
  exact ⟨d,m,rfl⟩


end CatLib.Frobenius.Gln.Tripod
