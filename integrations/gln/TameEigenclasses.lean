/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:44:01 +08:00
-/
import integrations.gln.InertiaInvariantWeights
import integrations.gln.ParabolicCurve
import integrations.gln.GaloisCosets

/-! # Local coboundaries for the top eigenclasses on a curve

At each place the Frobenius comparison is made in its actual degree.
The resulting primitive works on the whole inertia subgroup.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

open LocalFrobenius GeometricIndexFinite ComapCoprimePartFixed
open MultisetOfRthRoots LocalFactorRoots FormalCombinationPowerSums PuncturedLineFrobeniusOrbits
open adicCocycles
variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {l p : ℕ} [Fact l.Prime]
  {S : Finset (P ka K)} {κ : ℂ ≃+* PadicAlgCl l}
  {ρ : Representation ℂ (GK K) V}

variable {t : ClosureValuationSubring K} {z : GK K} {v : P ka K}
open FunctionFieldLFunctionRoots
variable [Fact p.Prime] [CharP ka p]
local notation "Γ" => GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK K))

theorem galois_is_local [CompactSpace (GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK K)))]
  (N : NormalInclusion (Γ).subtype) (P₀ : InvariantForm ρ)
  (z₀ : adicCocycles κ.toRingHom (pull ρ (Γ).subtype))
  (hK : B.IsFunField ka K) (hp : l ≠ p)
  (c : PlaceContinuous κ.toRingHom ρ) (pure : OpenPure S ρ)
  {a : GK K} (pow : ∀ x ∈ kSet (K := K) p, a x = x ^ Nat.card ka)
  {r : ℂ} (ev : End.HasEigenvector ((N.coefficients ρ).h1 (κ := κ.toRingHom)
      (c.comp N.continuous) a) r (mkClass κ.toRingHom (pull ρ (Γ).subtype) z₀))
  (large : middleRadius (Nat.card ka) ≤ ‖r‖)
  (nt : t ≠ ⊤) (kill : ∀ g, InertAt g t → Primary p g → ρ g = 1) :
    ∃ u : V, ∀ g : Γ, InertAt g.val t → adicCocycles.eval g z₀ = ρ g.val u - u := by
  have h : IsFunctionFieldCharPrimeToEll l p ka K := ⟨Fact.out,hp,inferInstance,inferInstance,hK⟩
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have hl : (l : ka) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff ka p]
    exact fun e => hp (((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp e).symm)
  obtain ⟨v,hv⟩ := FinitelyManyRamifiedPlaces.exists_place_eq_below (ka := ka) nt
  have q : 1 < Nat.card ka := Finite.one_lt_card
  have hn := place_deg_pos_of_isFunField (Fact.out : p.Prime) hK v
  have size := card_at (t := p) (v := v) (w := t) hK hv.symm
  have : Finite (IsLocalRing.ResidueField (below t)) :=
    Nat.finite_of_card_ne_zero (by rw [size]; exact pow_ne_zero _ (Nat.zero_lt_of_lt q).ne')
  obtain ⟨g,f,w⟩ := exists_frobenius_algClosure_pow_card t 1
  have fr : FrobAt g t := ⟨f,fun x m => by simpa only [pow_one] using w x m⟩
  let b : Γ := ⟨_,powers_geometric a pow g v.deg (constants_at (t := p) (v := v) hK hv.symm fr)⟩
  have geom : InertiaGroupAt t ≤ (Γ).subtype.range := by
    rw [Subgroup.range_subtype]
    exact fun x m => ge_in h nt (mem_inertiaGroupAt_iff.mp m) (Subgroup.mem_top _)
  have st (x) (m : x ∈ InertiaGroupAt t) : g*x*g⁻¹ ∈ InertiaGroupAt t := by
    have u := conjugate_inertia h nt (mem_inertiaGroupAt_iff.mp m) g
    rw [act_iff.mpr fr.1] at u
    exact mem_inertiaGroupAt_iff.mpr u
  have err (x) (m : x ∈ InertiaGroupAt t) :
      Primary p ((x ^ (Nat.card ka ^ v.deg))⁻¹ * (g*x*g⁻¹)) := by
    have i := mem_inertiaGroupAt_iff.mp m
    have z := isWildInertia_pow_inv_mul_frobenius_conj i.1 i.2 fr.1 fr.2
    rw [size] at z
    exact (primary_iff _).mpr fun M =>
      AffineCurveCorrespondences.WildInertiaFrobenius.wildPro p hK t nt _ z M
        (M.isOpen.mem_nhds M.one_mem)
  obtain ⟨u,hu⟩ := N.large_is_local (p := p) (l := r) P₀ z₀
    ((Nat.coprime_primes Fact.out Fact.out).mpr hp)
    c geom (fun g m => kill g (mem_inertiaGroupAt_iff.mp m)) (inertia_generator hK nt)
    q ev large hn (b := b) (f := g) (inv_mul_cancel_right g (a^v.deg)).symm st err
    (curveTheorems.factors.fixed_at (v := v) hK hl c pure hv.symm fr)
  exact ⟨u,fun g m => hu g (mem_inertiaGroupAt_iff.mpr m)⟩

theorem galois_weight_iff_local [CompactSpace (GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK K)))]
  (N : NormalInclusion (Γ).subtype) (P₀ : InvariantForm ρ)
  (z₀ : adicCocycles κ.toRingHom (pull ρ (Γ).subtype))
  (hK : B.IsFunField ka K) (hp : l ≠ p)
  (c : PlaceContinuous κ.toRingHom ρ) (pure : OpenPure S ρ)
  {a : GK K} (pow : ∀ x ∈ kSet (K := K) p, a x = x ^ Nat.card ka)
  {r : ℂ} (ev : End.HasEigenvector ((N.coefficients ρ).h1 (κ := κ.toRingHom)
      (c.comp N.continuous) a) r (mkClass κ.toRingHom (pull ρ (Γ).subtype) z₀))
  (tame : ∀ w : ClosureValuationSubring K, w ≠ ⊤ →
    ∀ g, InertAt g w → Primary p g → ρ g = 1) :
    ‖r‖ = middleRadius (Nat.card ka) ↔
      ∀ w : ClosureValuationSubring K, w ≠ ⊤ →
        ∃ u : V, ∀ g : Γ, InertAt g.val w → adicCocycles.eval g z₀ = ρ g.val u - u := by
  constructor
  · intro e w nw
    exact galois_is_local N P₀ z₀ hK hp c pure pow ev e.ge nw (tame w nw)
  intro loc
  refine galois_parabolic N P₀ z₀ hK hp (Z := B2.sS S) (S.finite_toSet.image _)
    pow c ?_ ?_ ?_ ev
  · rintro g ⟨w,m,i⟩
    obtain ⟨x,hx⟩ := FinitelyManyRamifiedPlaces.exists_place_eq_below (ka := ka) m.1
    exact pure.outside x (fun v => m.2 (hx ▸ mS.mpr v)) g ⟨w,hx.symm,i⟩
  · intro w m g hg
    obtain ⟨x,hx⟩ := FinitelyManyRamifiedPlaces.exists_place_eq_below (ka := ka) m.1
    have e := (pure.pure x (fun v => m.2 (hx ▸ mS.mpr v)) _ ⟨w,hx.symm,g,hg,rfl⟩).inv
    rwa [inv_inv] at e
  intro g w nw i
  obtain ⟨u,hu⟩ := loc w nw
  exact ⟨u,hu g i⟩

open Lean in
run_cmd do
  for name in [``cover_weights_degree, ``primary_error_at, ``galois_lower_at,
      ``galois_weight_at, ``galois_parabolic, ``galois_is_local,
      ``galois_weight_iff_local] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
