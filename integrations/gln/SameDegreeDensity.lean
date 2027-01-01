/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:59:47 +08:00
-/
import integrations.gln.PrescribedFrobenius

/-! # Simultaneous Chebotarev density for the geometric group

Every member of a finite list of geometric Galois elements can be
approximated at once by Frobenius elements of a single degree. This
reduces the two unrestricted tests to a bound on trace counts per degree.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open Filter IsLocalRing Topology Deformation RatFuncValuations RatFuncLinearPrimes
open External.Companion.Specialization External.Companion.Specialization.Mixed
open External.Companion.Specialization.Mixed.Line
open Rational
namespace Synchronous

private theorem common_field {E : Type} [Field E] {d : ℕ}
    (g : Fin d → GK E) (U : Set (Fin d → GK E)) (h : U ∈ 𝓝 g) :
    ∃ T : IntermediateField E (Cl E), FiniteDimensional E T ∧ IsGalois E T ∧
      ∀ y : Fin d → GK E, (∀ i, (g i)⁻¹ * y i ∈ T.fixingSubgroup) → y ∈ U := by
  rw [nhds_pi,Filter.mem_pi'] at h
  obtain ⟨I,V,v,u⟩ := h
  choose A a p q using fun i => mem_nhds_iff.mp (v i)
  let W := ⋂ i, (fun x => g i * x) ⁻¹' A i
  have w : IsOpen W := isOpen_iInter_of_finite fun i =>
    (p i).preimage (continuous_const.mul continuous_id)
  have o : (1 : GK E) ∈ W := mem_iInter.mpr fun i => by simpa using q i
  obtain ⟨N,j,_,l⟩ := exists_open_normal_subgroup_subset W w o
  obtain ⟨T,f,r,e⟩ := exists_finite_isGalois_fixingSubgroup_le N j
  refine ⟨T,f,r,fun y hy => u fun i _ => a i ?_⟩
  have m := mem_iInter.mp (l (e (hy i))) i
  simpa using m

end Synchronous

theorem same_degree_density (k : Type) [Field k] [Finite k] : SameDegreeDensity k := by
  intro Z hZ d g U hU
  obtain ⟨p,cp⟩ := CharP.exists k
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have f : B.IsFunField k (RatFunc k) := RatFuncLinearPrimes.isFunField
  obtain ⟨T,fd,gal,w⟩ := Synchronous.common_field (includeGeo k ∘ g) U hU
  have : IsScalarTower k (RatFunc k) T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have fixes (i : Fin d) (x : T) (h : IsAlgebraic k x) :
      includeGeo k (g i) x.val = x.val := by
    apply (Rational.image k _).mp (show includeGeo k (g i) ∈ (includeGeo k).range from ⟨_,rfl⟩)
      (⟨x.val,mem_algebraicClosure_iff.mpr
        (h.algHom (IsScalarTower.toAlgHom k T (Ω k)))⟩ : Rational.const k)
  obtain ⟨t,m⟩ := (eventually_all.mpr fun i =>
    Synchronous.prescribe T f (includeGeo k (g i)) (fixes i) hZ).exists
  choose W ne good card y a b using m
  refine ⟨Synchronous.degree k (RatFunc k) T t,y,w y b,fun i => ?_⟩
  let v : P k (RatFunc k) := ⟨below (W i),algebraMap_const_mem_valuationSubring₂ _,ne i⟩
  have q := card_at (t := p) f (v := v) (w := W i) rfl
  have e : Synchronous.degree k (RatFunc k) T t = v.deg :=
    Nat.pow_right_injective (show 2 ≤ Nat.card k from Finite.one_lt_card)
      ((card i).symm.trans q)
  rw [e]
  refine ⟨v.val,good i,⟨ne i,B2.one_le_place_degree inferInstance f v,
    q,W i,rfl,(a i).1,?_⟩,fun z =>
      constants_at f (v := v) rfl (a i) _ (Tripod.finite_scalar (p := p) z)⟩
  rw [← q]
  exact (a i).2

theorem simple_of_bounded (b : BoundedTraces) : SimpleTraces := by
  intro ℓ _ h N
  obtain ⟨p,r,s,t⟩ := b ℓ h N
  refine ⟨p,r,s,?_⟩
  intro k _ _ _ V _ _ _ ρ A
  exact A.trace_of_bounded (same_degree_density k) (t k V ρ A)

open External

theorem all_lengths_of_bounded (b : BoundedTraces) {r : ℕ} (hr : 0 < r) : AllLengths r :=
  all_lengths_of_simple_traces (simple_of_bounded b) hr

theorem ordered_of_bounded (b : BoundedTraces) : OrderedForms ∧ OrderedBoundary :=
  ordered_of_simple_traces (simple_of_bounded b)

open Lean in
run_cmd do
  for name in [``Gln.same_degree_density, ``Gln.simple_of_bounded, ``Gln.all_lengths_of_bounded,
      ``Gln.ordered_of_bounded] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
