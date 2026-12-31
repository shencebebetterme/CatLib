/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:24:41 +08:00
-/
import integrations.gln.TripodInertia
import Lean.Util.CollectAxioms

/-! # Cyclic weights for a pair acting on the triply punctured line -/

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
    {u : (End ℂ V)ˣ} {v : V} {M : ℕ} {m : ProfiniteInt₃} {f : F2}

/-- Only the second lower bound needs a torsion hypothesis at one. -/
theorem Realized.zero_weights (r : Realized p m f) (hp : ℓ ≠ p)
    (c : PlaceContinuous κ.toRingHom ρ) (s : Spanning ρ v) (b : u.val v = v)
    (pos : 0 < M) (x : ρ (proj p fx)^M = 1)
    (i : ∀ g, u.val * ρ (proj p g) = ρ (proj p (act m f g)) * u.val) :
    (∀ z ∈ u.val.charpoly.roots, 1 ≤ ‖z‖) ∧
    (ρ (proj p fy)^M = 1 → ∀ z ∈ (ρ (proj p f) * u.val).charpoly.roots, 1 ≤ ‖z‖) ∧
    ((∀ z ∈ u.val.charpoly.roots, ‖z‖ ≤ 1) → ρ.IsSemisimpleRepresentation) := by
  obtain ⟨j,π,A,field,fin,char,F,t,_,d,⟨R⟩⟩ := r
  have q (w : P p) : u.val * ρ w = ρ (F w) * u.val := by
    obtain ⟨g,rfl⟩ := primeToMap_surjective w
    rw [show F (primeToMap F2 p g) = _ from d g]
    exact i g
  obtain ⟨a,h,τ,fr,fr',ct,ma,mh,w⟩ := R.arithmetic c s b q
  have off : ∀ z ∈ InertiaOff₂ (cuts A), τ z = 1 := by
    intro z m
    obtain ⟨g,v,rfl⟩ := off_inert hp m
    rw [w,R.outside g v,map_one]
  have l := point hp R w t.zero c pos x (zero_at A) R.zero fr
  let H := GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK (RatFunc A)))
  have eq : Set.range (pull τ H.subtype) = Set.range ρ := by
    ext z
    constructor
    · rintro ⟨g,rfl⟩
      obtain ⟨a,e⟩ := (show g.val ∈ (includeGeo A).range by
        rw [geo_special (p := p)]; exact g.2)
      exact ⟨_,(w a).symm.trans (congrArg τ e)⟩
    rintro ⟨g,rfl⟩
    obtain ⟨a,rfl⟩ := R.onto g
    have m : includeGeo A a ∈ H := by
      unfold H
      rw [← geo_special]
      exact ⟨a,rfl⟩
    exact ⟨⟨_,m⟩,w a⟩
  have cy : Cyclic H.subtype τ a := by
    refine ⟨v,by rw [ma]; exact b,fun S h => s S fun z => ?_⟩
    obtain ⟨g,e⟩ := (show ρ z ∈ Set.range (pull τ H.subtype) by rw [eq]; exact mem_range_self z)
    rw [← e]
    exact h g
  obtain ⟨lo,ss⟩ := cyclic_curve (κ := κ) RatFuncLinearPrimes.isFunField hp cuts_finite cut_exists ct off l
  have la := lo cy a l
  unfold Lower at la
  rw [ma] at la
  refine ⟨la,fun y => ?_,fun upper => ?_⟩
  · have lh := lo cy h (point hp R w t.one c pos y (one_at A) R.one fr')
    unfold Lower at lh
    rwa [mh] at lh
  have pure : PureAt τ a := by rw [PureAt,ma]; exact fun z hz => le_antisymm (upper z hz) (la z hz)
  have sem : (pull τ H.subtype).IsSemisimpleRepresentation := ss pure
  rwa [semisimple_iff_trace_separates,eq,← semisimple_iff_trace_separates] at sem

/-- Two Frobenius lower bounds and a splitting criterion. The geometric
group may be infinite and the two marked inertia operators need not have
the same order. A common positive multiple is sufficient. -/
theorem Realized.weights (r : Realized p m f) (hp : ℓ ≠ p)
    (c : PlaceContinuous κ.toRingHom ρ) (s : Spanning ρ v) (b : u.val v = v)
    (pos : 0 < M) (x : ρ (proj p fx)^M = 1) (y : ρ (proj p fy)^M = 1)
    (i : ∀ g, u.val * ρ (proj p g) = ρ (proj p (act m f g)) * u.val) :
    (∀ z ∈ u.val.charpoly.roots, 1 ≤ ‖z‖) ∧
    (∀ z ∈ (ρ (proj p f) * u.val).charpoly.roots, 1 ≤ ‖z‖) ∧
    ((∀ z ∈ u.val.charpoly.roots, ‖z‖ ≤ 1) → ρ.IsSemisimpleRepresentation) := by
  obtain ⟨lo,hi,ss⟩ := r.zero_weights hp c s b pos x i
  exact ⟨lo,hi y,ss⟩

open Lean in
run_cmd do
  for name in [``geo_special, ``off_inert, ``point,
      ``Realized.zero_weights, ``Realized.weights] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Tripod
