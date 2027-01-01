/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:57:10 +08:00
-/
import CatLib.FusionCategory.Frobenius.QuasiRigid.LocalSpectrum
import integrations.gln.TameEigenclasses

/-! # The top weight on the image of a punctured curve

The map from the absolute Galois group need not be surjective.
The comparison exponent is measured over the ground field of the chart.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open LocalFrobenius GeometricIndexFinite ComapCoprimePartFixed
open MultisetOfRthRoots LocalFactorRoots FormalCombinationPowerSums PuncturedLineFrobeniusOrbits
open adicCocycles
variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {l p : ℕ} [Fact l.Prime]
  {S : Finset (P ka K)} {κ : ℂ ≃+* PadicAlgCl l}


variable {t : ClosureValuationSubring K} {z : GK K} {v : P ka K}
open FunctionFieldLFunctionRoots
variable [Fact p.Prime] [CharP ka p]
  {A Q : Type} [Group A] [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A]
  [Group Q] [TopologicalSpace Q] [CompactSpace Q]
  {i : Q →* A} {σ : Representation ℂ A V}

theorem local_on_image (N : NormalInclusion i) (P₀ : InvariantForm σ)
    (z₀ : adicCocycles κ.toRingHom (pull σ i))
    (hK : B.IsFunField ka K) (hp : l ≠ p) (f : GK K →* A) (cf : Continuous f)
    (c : PlaceContinuous κ.toRingHom σ) (pure : OpenPure S (pull σ f))
    {a : A} {q n : ℕ} (hq : 1 < q) (hn : 0 < n) (nt : t ≠ ⊤)
    (size : Nat.card (IsLocalRing.ResidueField (below t)) = q ^ n)
    (geo : ∀ x, InertAt x t → f x ∈ i.range)
    (kill : ∀ x, InertAt x t → Primary p (f x) → σ (f x) = 1)
    (pow : ∀ g, FrobAt g t → ∃ b, f g = i b * a^n)
    {r : ℂ} (ev : End.HasEigenvector ((N.coefficients σ).h1 (κ := κ.toRingHom)
      (c.comp N.continuous) a) r (mkClass _ _ z₀))
    (large : middleRadius q ≤ ‖r‖) :
    ∃ u : V, ∀ x : Q, i x ∈ (InertiaGroupAt t).map f → eval x z₀ = σ (i x) u - u := by
  have h : IsFunctionFieldCharPrimeToEll l p ka K := ⟨Fact.out,hp,inferInstance,inferInstance,hK⟩
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have hl : (l : ka) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff ka p]
    exact fun e => hp (((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp e).symm)
  obtain ⟨v,hv⟩ := FinitelyManyRamifiedPlaces.exists_place_eq_below (ka := ka) nt
  have : Finite (IsLocalRing.ResidueField (below t)) :=
    Nat.finite_of_card_ne_zero (by rw [size]; exact pow_ne_zero _ (Nat.zero_lt_of_lt hq).ne')
  obtain ⟨g,k,w⟩ := exists_frobenius_algClosure_pow_card t 1
  have fr : FrobAt g t := ⟨k,fun x m => by simpa only [pow_one] using w x m⟩
  obtain ⟨b,eq⟩ := pow g fr
  obtain ⟨x,gx⟩ := inertia_generator (p := p) hK nt
  refine N.large_is_local (p := p) (l := r) P₀ z₀
    ((Nat.coprime_primes Fact.out Fact.out).mpr hp) c ?_ ?_ ⟨f x,gx.map f cf⟩
    hq ev large hn eq ?_ ?_ ?_
  · rintro _ ⟨y,m,rfl⟩
    exact geo y (mem_inertiaGroupAt_iff.mp m)
  · rintro _ ⟨y,m,rfl⟩ hy
    exact kill y (mem_inertiaGroupAt_iff.mp m) hy
  · rintro _ ⟨y,m,rfl⟩
    have u := conjugate_inertia h nt (mem_inertiaGroupAt_iff.mp m) g
    rw [act_iff.mpr fr.1] at u
    exact ⟨g*y*g⁻¹,mem_inertiaGroupAt_iff.mpr u,by rw [map_mul,map_mul,map_inv]⟩
  · rintro _ ⟨y,m,rfl⟩
    have e := mem_inertiaGroupAt_iff.mp m
    have z := isWildInertia_pow_inv_mul_frobenius_conj e.1 e.2 fr.1 fr.2
    rw [size] at z
    rw [← map_pow,← map_inv,← map_inv,← map_mul,← map_mul,← map_mul]
    apply Primary.map _ f cf
    exact (primary_iff _).mpr fun M =>
      AffineCurveCorrespondences.WildInertiaFrobenius.wildPro p hK t nt _ z M
        (M.isOpen.mem_nhds M.one_mem)
  · rw [← map_inv]
    exact FixedBound.of_pull
      (curveTheorems.factors.fixed_at (v := v) hK hl (c.comp cf) pure hv.symm fr)

open Lean in
run_cmd do
  for name in [``local_on_image] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
