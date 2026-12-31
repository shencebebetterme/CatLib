/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:23:49 +08:00
-/
import integrations.gln.TripodPlaces
import Lean.Util.CollectAxioms

/-! # Finite local order at the two marked Frobenius lifts -/

noncomputable section
namespace CatLib.Frobenius.Gln.Tripod
open Function Set PadicSections PadicSections.GrothendieckTeichmullerTheory
open External.Companion External.Companion.Specialization External.Companion.Specialization.Mixed
open External.Companion.Specialization.Mixed.Line
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open PadicSections.G HE FunctionFieldLanglands ProductFormulaTraceTheory
open GeometricIndexFinite PadicSections.B
open RatFuncValuations RatFuncLinearPrimes FunctionFieldLFunctionRoots₂
open External.Companion.Weights Module
variable {k : Type} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]

variable {ℓ : ℕ} [Fact ℓ.Prime] {W : ValuationSubring (Cl (RatFunc k))}
    {g : GK (RatFunc k)}
open Rational

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {κ : ℂ ≃+* PadicAlgCl ℓ} {ρ : Representation ℂ (P p) V}
    {τ : Representation ℂ (GK (RatFunc k)) V}
    {π : Map} {j : Qb →+* ℂ} {F : P p →* P p} {f : P p}
    {r : F2} {t : RatFuncClosure₂} {a : k} {x : Ω k} {M : ℕ}

omit [Fact p.Prime] [FiniteDimensional ℂ V] in
theorem order_in_range (c : PlaceContinuous κ.toRingHom ρ) (e : ρ (proj p r)^M = 1)
    (z : ProfiniteInt₃) : ρ (proj p (zp r z))^M = 1 := by
  let s := ρ.toHomUnits.comp (proj p)
  have h : s r ^ M = 1 := Units.ext (by rw [← map_pow]; change ρ (proj p (r ^ M)) = 1; rw [map_pow,map_pow,e])
  rw [← map_pow,← map_pow]
  apply K.hat_ind (S := {b | ρ (proj p (zp r b ^ M)) = 1})
    ((c.comp (primeToMap_continuous.comp ((K.continuous_profinitePow r).pow M))).closed_equal
      (.const 1)) _ z
  intro g
  rw [mem_ofPred_eq,K.profinitePow_of]
  have q : s ((r^g.toAdd)^M) = 1 := by
    rw [map_pow,map_zpow,← zpow_natCast,← zpow_mul,zpow_mul',zpow_natCast,h,one_zpow]
  exact congrArg Units.val q

omit [Fact p.Prime] [FiniteDimensional ℂ V] in
theorem order_at (b : Gen j π t r) (c : PlaceContinuous κ.toRingHom ρ) (e : ρ (proj p r)^M = 1) :
    ∃ U : ValuationSubring RatFuncClosure₂, constants Qb U ∧ U.valuation t < 1 ∧
      ∀ w ∈ Axis.stabilizing (External.Companion.Specialization.Mixed.Line.Base Qb tt) U,
        ρ (map π p w)^M = 1 := by
  obtain ⟨U,h,u,l⟩ := b.1
  refine ⟨U,h,u,fun w y => ?_⟩
  obtain ⟨z,m⟩ := show mark π w ∈ range (zp r) by
    rw [← l,← marking_inertia]
    exact ⟨w,y,rfl⟩
  change ρ (proj p (mark π w))^M = 1
  rw [← m]
  exact order_in_range c e z

omit [FiniteDimensional ℂ V] in
theorem point (hp : ℓ ≠ p)
    (R : Realization (map π p) (Rational.const k) (coord k) (Nat.card k) F f)
    (w : ∀ g, τ (includeGeo k g) = ρ (R.η g)) (b : Gen j π t r)
    (c : PlaceContinuous κ.toRingHom ρ) (u : 0 < M) (e : ρ (proj p r)^M = 1)
    (q : ParameterAt k x a)
    (d : Controls (map π p) t R.η x)
    (s : PointLift (Rational.const k) x (Nat.card k) g.toRingEquiv) :
    AtPoint k τ g := by
  obtain ⟨U,i,h,l⟩ := order_at b c e
  obtain ⟨W,r,v⟩ := q.frob (p := p) s
  refine ⟨TameLine.line (some a),W,r,v,M,u,?_⟩
  rintro y ⟨Y,z,hY⟩
  obtain ⟨g,j,rfl⟩ := special_inert hp (fun eq => (TameLine.line (some a)).property.2
    (z.symm.trans (by rw [eq]; rfl))) hY
  obtain ⟨a,w',v',b'⟩ := d i h (scalar_integral (p := p) Y) (q.small.mpr z) g j
  have n := l _ v'
  rw [b',← map_pow,conj_pow] at n
  rw [map_pow,w,← map_pow]
  have m := congrArg (fun t => ρ a⁻¹ * t * ρ a) n
  rwa [← map_mul,← map_mul,← mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right,
    mul_one,← map_mul,inv_mul_cancel,map_one] at m

end CatLib.Frobenius.Gln.Tripod
