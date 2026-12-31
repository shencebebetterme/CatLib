/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:23:00 +08:00
-/
import integrations.gln.TripodConstants
import Lean.Util.CollectAxioms

/-! # The rational places of the marked special line -/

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


open TameLine (line)

variable (k) in
def cuts : ValuationSubringSet (RatFunc k) :=
  insert (line (none : Option k)).val (range fun a : k => (line (some a)).val)

theorem cuts_finite : (cuts k).Finite := (finite_range _).insert _
omit [Finite k] in
theorem cut_exists : ∃ v ∈ cuts k, v ≠ ⊤ :=
  ⟨(line none).val,mem_insert _ _,(line (none : Option k)).property.2⟩

def ParameterAt (k : Type) [Field k] (x : Ω k) (a : k) : Prop :=
  ∀ W : ValuationSubring (Ω k), W.valuation x =
    W.valuation (algebraMap (RatFunc k) _ (RatFunc.X - RatFunc.C a))

theorem zero_at (k : Type) [Field k] : ParameterAt k (coord k) 0 := by
  intro W
  rw [map_zero,sub_zero]

theorem one_at (k : Type) [Field k] : ParameterAt k (1-coord k) 1 := by
  intro W
  rw [map_one,map_sub (algebraMap (RatFunc k) _),map_one,W.valuation.map_sub_swap]

variable {a : k} {x : Ω k}

theorem ParameterAt.small (e : ParameterAt k x a) :
    W.valuation x < 1 ↔ below W = (line (some a)).val := by
  rw [e,← valuation_comap_algebraMap_lt_one_iff₂]
  change (below W).valuation _ < 1 ↔ _
  exact ⟨TameLine.centered _ a,fun t => by rw [t]; exact (TameLine.finite_unif a).1⟩

theorem ParameterAt.unit (e : ParameterAt k x a) (o : IsPlaceOff (cuts k) W) :
    W.valuation x = 1 := by
  rw [e,← comap_unit]
  change (below W).valuation (RatFunc.X - RatFunc.C a) = 1
  obtain ⟨v,h⟩ := TameLine.place_below o.1
  obtain ⟨_|t,b⟩ := pl_surjective₃ v
  · rw [b] at h
    exact (o.2 (.inl h)).elim
  rw [h,b,(pl_valuation_isEquiv_wv _).eq_one_iff_eq_one]
  by_contra n
  have u := (wv_some_X_sub_C_ne_one_iff _ _).mp n
  rw [b,u] at h
  exact o.2 (.inr ⟨a,h.symm⟩)

include p in
theorem ParameterAt.frob (e : ParameterAt k x a)
    (u : PointLift (Rational.const k) x (Nat.card k) g.toRingEquiv) :
    ∃ W, below W = (line (some a)).val ∧ FrobAt g W := by
  obtain ⟨W,_,b,t⟩ := u
  have r := e.small.mp b
  have w := (Gln.Line.at_rational (t := p) (v := line (some a)) r (deg_pl_ue_eq_one a)).1
  exact ⟨W,r,t.stable,fun x h => by rw [w]; exact t.power x h⟩

theorem off_inert (hp : ℓ ≠ p) (m : g ∈ InertiaOff₂ (cuts k)) :
    ∃ d ∈ outside (Rational.const k) (coord k), includeGeo k d = g := by
  obtain ⟨W,o,t⟩ := m
  obtain ⟨d,h,e⟩ := special_inert hp o.1 t
  exact ⟨d,⟨W,scalar_integral (p := p) W,(zero_at k).unit o,(one_at k).unit o,h⟩,e⟩


end CatLib.Frobenius.Gln.Tripod
