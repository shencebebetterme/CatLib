/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 07:22:42 +08:00
-/
import integrations.gln.FieldInduction
import integrations.gln.InvariantLines

/-! # Leading invariant eigenvalues at the generic point

Descend each unramified representation to the group of the principal
open. Identify every point test there with a Frobenius of the field
and apply the finite-quotient detection argument on a single line.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.FunctionFieldLanglands
open IsLocalRing SpecializationValuationComparison
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 230000
open scoped Classical
open HE LocalSystemEquidistribution FrobeniusDegreeDensity
open External.Companion
set_option synthInstance.maxHeartbeats 35000
namespace Relative
open Valuations SpecializationOpenStabilizer
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed
open External.Companion.Affine Affine.NormalExtension Geometric
variable {k V W : Type} [Field k] [Finite k]
    {p ℓ t : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
variable {J : Type} [Finite J] [Fact t.Prime] [CharP k t]
    {a : MvPolynomial J k}
local notation "R₀" => MvPolynomial J k
local notation "Gal₀" => FractionFieldGaloisGroup (MvPolynomial J k)

omit [FiniteDimensional ℂ V] in
private theorem lifts {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] [CompactSpace G]
    (P : NormalExtension R) (a : R) (r : G →* P.G) (cr : Continuous r)
    (onto : Function.Surjective r) (inj : Function.Injective r)
    {ρ : Representation ℂ G V} (c : PlaceContinuous κ.toRingHom ρ)
    (h : ∀ g, r g ∈ P.inertia a → ρ g = 1) : ((P.project a).comp r).ker ≤ ρ.ker := by
  let H := ρ.ker.map r
  have n : H.Normal := Subgroup.Normal.map inferInstance _ onto
  have u : IsClosed (H : Set P.G) :=
    ((show IsClosed (ρ.ker : Set G) from c.closed_equal (.const 1)).isCompact.image
      cr).isClosed
  have l : P.relations a ≤ H := by
    apply Subgroup.topologicalClosure_minimal _ _ u
    apply Subgroup.normalClosure_le_normal
    intro g m
    obtain ⟨g,rfl⟩ := onto g
    exact ⟨g,h g m,rfl⟩
  intro g m
  obtain ⟨y,hy,e⟩ := l ((QuotientGroup.eq_one_iff (r g)).mp m)
  exact inj e ▸ hy

omit [FiniteDimensional ℂ V] in
private theorem factor_of_le {G H : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [T2Space H] (π : G →* H)
    (cont : Continuous π) (onto : Function.Surjective π)
    {ρ : Representation ℂ G V} (c : PlaceContinuous κ.toRingHom ρ) (le : π.ker ≤ ρ.ker) :
    ∃ σ : Representation ℂ H V, PlaceContinuous κ.toRingHom σ ∧ ρ = pull σ π := by
  choose s e using fun y => onto y
  have z (g) : ρ (s (π g)) = ρ g := by
    have l : ρ (s (π g) * g⁻¹) = 1 :=
      le (by rw [MonoidHom.mem_ker,map_mul,map_inv,e,mul_inv_cancel])
    rw [← one_mul (ρ g),← l,← map_mul,inv_mul_cancel_right]
  let f : Representation ℂ H V :=
    { toFun := fun y => ρ (s y)
      map_one' := by simpa using z 1
      map_mul' := fun x y => by simpa only [map_mul,e] using z (s x * s y) }
  have eq : ρ = pull f π := MonoidHom.ext fun g => (z g).symm
  refine ⟨f,fun w => ?_,eq⟩
  apply (cont.isClosedMap.isQuotientMap cont onto).continuous_iff.mpr
  rw [eq] at c
  exact c w

omit [FiniteDimensional ℂ V] in
theorem Unram.factor (t : ℕ) [Fact t.Prime] [CharP k t] {ρ : Representation ℂ Gal₀ V}
    (h : Unram k a ρ) (c : PlaceContinuous κ.toRingHom ρ)
    (C : Constants (generic R₀) k) :
    let X := OpenChart.full C a
    ∃ σ : Representation ℂ X.A V, PlaceContinuous κ.toRingHom σ ∧ ρ = pull σ (project X) := by
  let X := OpenChart.full C a
  have le : (project X).ker ≤ ρ.ker := lifts (generic R₀) a (restrictDeck R₀) restrict_cont
    restrict_surj restrict_inj c (fun g m => h g ((inertia_iff t).mpr m))
  exact factor_of_le (project X) (project_cont X) (project_surj X) c le

theorem field_tests {C : Constants (generic R₀) k} (X : OpenChart C a)
    {b : ∃ n : ℕ+, Nonempty (Point a t n)} {y : X.A} (m : y ∈ Chart.arithmeticTests X b) :
    ∃ g n, (g,n) ∈ points k a ∧ project X g = y := by
  obtain ⟨n,z,⟨L,f,_,u,nz,_,e⟩,eq⟩ := (X.unramified.forward_iff X.onto b _).mp m
  obtain ⟨g,rfl⟩ := restrict_surj z
  refine ⟨g,n.val,⟨n.pos,(at_iff t).mpr ⟨L,f,u,nz,?_⟩⟩,inv_injective eq⟩
  intro x
  rw [← FiniteField.natCard_extension k t n.val]
  exact e x

theorem fixed (hp : p ≠ t) (hl : ℓ ≠ t) : Fixed k κ ι := by
  intro I _ V W _ _ _ _ _ _ ρ τ c d a na pair g dg
  let C := constants (algebraMap k (MvPolynomial I k))
  let X := OpenChart.full C a
  let b := affine_point t na
  obtain ⟨σ,u,rfl⟩ := pair.left.factor t c C
  obtain ⟨δ,v,rfl⟩ := pair.right.factor t d C
  have eq : ((project X).comp (G0 (MvPolynomial I k)).subtype).range = X.i.range := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨geom X x,((square X).commute _).symm⟩
    rintro ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := (square X).surj x
    exact ⟨x,(square X).commute _⟩
  rw [X.inclusion.invariant_pull (Geometric.inclusion _) (project X) eq σ,
    X.inclusion.invariant_pull (Geometric.inclusion _) (project X) eq δ]
  have da := (project_degree X).mpr dg
  rw [pow_one] at da
  refine Chart.invariants X b hp hl da u v ?_ ?_
  · intro x m
    obtain ⟨y,n,h,rfl⟩ := field_tests X m
    exact pair.bound y n h
  intro x m
  obtain ⟨y,n,h,rfl⟩ := field_tests X m
  exact pair.matching y n h

open Lean in
run_cmd do
  for name in [``AffineCurve.strict_comparison, ``invariant_curve, ``Chart.invariants,
      ``field_tests, ``fixed] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end Relative
end CatLib.Frobenius.Gln
