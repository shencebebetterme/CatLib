/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 03:08:15 +08:00
-/
import integrations.gln.GaloisWeights

/-! # Upper weights at a selected geometric puncture

The regular representation of an arithmetic finite quotient handles
every component of the geometric cover. Evaluate at the identity
after raising Frobenius to a power that fixes it.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G
open FunctionFieldLanglands ProductFormulaTraceTheory
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open HE HR LocalFrobenius GeometricIndexFinite ComapCoprimePartFixed
open Module adicCocycles
variable {ℓ p : ℕ} [Fact ℓ.Prime] {k K : Type} [Field k] [Field K] [Algebra k K]
  {H : Subgroup (GK K)} {Z : ValuationSubringSet K}
local notation "Γ" => GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK K))
local notation "Δ" => GeometricGaloisSubgroup₇ p H

def geoInclusion (p : ℕ) (H : Subgroup (GK K)) :
    GeometricGaloisSubgroup₇ p H →* GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK K)) :=
  Subgroup.inclusion (ge_mono le_top)

variable {F : Type} [Group F] {f : GK K →* F} {w : ClosureValuationSubring K}

theorem geo_kernel (p : ℕ) (o : IsOpen (H : Set (GK K))) (ker : f.ker = H) :
    KernelInclusion (geoInclusion p H) (f.comp (GeometricGaloisSubgroup₇ p
      (⊤ : Subgroup (GK K))).subtype) := by
  refine ⟨continuous_subtype_val.subtype_mk _,Subgroup.inclusion_injective _,?_,?_⟩
  · ext g
    change (∃ x, geoInclusion p H x = g) ↔ g.val ∈ f.ker
    rw [ker]
    constructor
    · rintro ⟨x,rfl⟩
      exact ge_le x.property
    exact fun m => ⟨⟨g.val,ge_of g.property m⟩,rfl⟩
  change IsOpen (Subtype.val ⁻¹' (f.ker : Set (GK K)) : Set (GeometricGaloisSubgroup₇ p
    (⊤ : Subgroup (GK K))))
  rw [ker]
  exact o.preimage continuous_subtype_val

theorem geo_inertia (h : IsFunctionFieldCharPrimeToEll ℓ p k K) (hw : below w ∈ Z)
    (off : InertiaOff₂ Z ⊆ H) :
    ∀ g : Γ, g.val ∈ InertiaOff₂ Z → ∀ b : Γ,
      ∃ y ∈ otherInertia Δ w, geoInclusion p H y = b*g*b⁻¹ := by
  intro g m b
  have d := stable_off h Z g.val m b.val
  obtain ⟨v,hv,z⟩ := d
  have j := ge_in h hv.1 z (off ⟨v,hv,z⟩)
  refine ⟨⟨_,j⟩,⟨v,hv.1,fun e => hv.2 ?_,z⟩,rfl⟩
  rw [← InvariantCharactersPart03.ob (H := Δ) v,e,InvariantCharactersPart03.ob]
  exact hw

variable [Fact p.Prime] [Finite k] [CharP k p]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {κ : ℂ ≃+* PadicAlgCl ℓ} {ρ : Representation ℂ (GK K) V}

theorem cover_weights_degree [CompactSpace (GeometricGaloisSubgroup₇ p H)] [Finite F]
    (L : NormalInclusion (Δ).subtype) (o : IsOpen (H : Set (GK K))) (ker : f.ker = H)
    (hK : B.IsFunField k K) (hp : ℓ ≠ p) (few : Z.Finite) (hw : below w ∈ Z)
    (nt : below w ≠ ⊤) (a : GK K) (pow : ∀ x ∈ kSet (K := K) p, a x = x ^ Nat.card k)
    {b : GK K} {e : ℕ} (hb : ∃ g : Γ, b = g.val * a^e)
    {n : ℕ} (ha : f (b^n) = 1) (off : InertiaOff₂ Z ⊆ H)
    (c : PlaceContinuous κ.toRingHom ρ) (unr : ∀ g ∈ InertiaOff₂ Z, ρ g = 1)
    (pure : ∀ w, IsPlaceOff Z w → ∀ g, FrobAt g w → PureAt ρ g)
    {D : Set Δ} (sub : ∀ g : Δ, g.val ∈ InertiaOff₂ Z → g ∈ D) :
    WeightSource ((Nat.card k ^ e)^n)
      ((L.coefficients ρ).h1 (κ := κ.toRingHom) (c.comp L.continuous) (b^n))
      (vanishingClasses κ.toRingHom (pull ρ (Δ).subtype) D) := by
  have h : IsFunctionFieldCharPrimeToEll ℓ p k K := ⟨Fact.out,hp,inferInstance,inferInstance,hK⟩
  have : CompactSpace Γ := geo_compact h (H := ⊤) isOpen_univ
  have d := regularTwist.cont f c (by rw [ker]; exact o)
  have u := geo_kernel p o ker
  have N := geo_normal p (⊤ : Subgroup (GK K))
  refine u.weights (D := {g | g.val ∈ InertiaOff₂ Z}) N L c d b ha ?_ ?_
  · intro g m b
    obtain ⟨v,hv,z⟩ := stable_off h Z g.val m b.val
    have j := ge_in h hv.1 z (off ⟨v,hv,z⟩)
    exact ⟨⟨_,j⟩,sub _ ⟨v,hv,z⟩,rfl⟩
  have W := galois_weights N hK hp few ⟨_,hw,nt⟩ a pow d
    (fun g m => regularTwist.trivial f (unr _ m) ((MonoidHom.mem_ker).mp (ker.symm ▸ off m)))
    (fun v m g k => regularTwist.pure f (pure _ m g k))
  refine W.map LinearMap.id e ?_ (fun x h => ⟨x,h,rfl⟩)
  obtain ⟨g,rfl⟩ := hb
  intro x
  rw [map_mul,show g.val = (Γ).subtype g from rfl,N.h1_trivial d,one_mul,map_pow]
  rfl

theorem cover_weights_off [CompactSpace (GeometricGaloisSubgroup₇ p H)] [Finite F]
    (L : NormalInclusion (Δ).subtype) (o : IsOpen (H : Set (GK K))) (ker : f.ker = H)
    (hK : B.IsFunField k K) (hp : ℓ ≠ p) (few : Z.Finite) (hw : below w ∈ Z)
    (nt : below w ≠ ⊤) (a : GK K) (pow : ∀ x ∈ kSet (K := K) p, a x = x ^ Nat.card k)
    {n : ℕ} (ha : f (a^n) = 1) (off : InertiaOff₂ Z ⊆ H)
    (c : PlaceContinuous κ.toRingHom ρ) (unr : ∀ g ∈ InertiaOff₂ Z, ρ g = 1)
    (pure : ∀ w, IsPlaceOff Z w → ∀ g, FrobAt g w → PureAt ρ g)
    {D : Set Δ} (sub : ∀ g : Δ, g.val ∈ InertiaOff₂ Z → g ∈ D) :
    WeightSource ((Nat.card k)^n)
      ((L.coefficients ρ).h1 (κ := κ.toRingHom) (c.comp L.continuous) (a^n))
      (vanishingClasses κ.toRingHom (pull ρ (Δ).subtype) D) := by
  have e : ∃ g : Γ, a = g.val * a^1 := ⟨1,by simp⟩
  simpa only [pow_one] using
    cover_weights_degree L o ker hK hp few hw nt a pow e ha off c unr pure sub


theorem cover_weights [CompactSpace (GeometricGaloisSubgroup₇ p H)] [Finite F]
    (L : NormalInclusion (Δ).subtype) (o : IsOpen (H : Set (GK K))) (ker : f.ker = H)
    (hK : B.IsFunField k K) (hp : ℓ ≠ p) (few : Z.Finite) (hw : below w ∈ Z)
    (nt : below w ≠ ⊤) (a : GK K) (pow : ∀ x ∈ kSet (K := K) p, a x = x ^ Nat.card k)
    {n : ℕ} (ha : f (a^n) = 1) (off : InertiaOff₂ Z ⊆ H)
    (c : PlaceContinuous κ.toRingHom ρ) (unr : ∀ g ∈ InertiaOff₂ Z, ρ g = 1)
    (pure : ∀ w, IsPlaceOff Z w → ∀ g, FrobAt g w → PureAt ρ g) :
    WeightSource ((Nat.card k)^n)
      ((L.coefficients ρ).h1 (κ := κ.toRingHom) (c.comp L.continuous) (a^n))
      (vanishingClasses κ.toRingHom (pull ρ (Δ).subtype) (otherInertia Δ w)) := by
  refine cover_weights_off L o ker hK hp few hw nt a pow ha off c unr pure ?_
  rintro g ⟨v,hv,z⟩
  refine ⟨v,hv.1,fun e => hv.2 ?_,z⟩
  rw [← InvariantCharactersPart03.ob (H := Δ) v,e,InvariantCharactersPart03.ob]
  exact hw

open Lean in
run_cmd do
  for name in [``cover_weights_degree, ``cover_weights_off, ``cover_weights] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
