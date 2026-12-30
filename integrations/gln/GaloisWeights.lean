/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 03:06:32 +08:00
-/
import integrations.gln.CurveResidues
import integrations.gln.PointCurves
import CatLib.FusionCategory.Frobenius.ShapiroWeights

/-! # Weight bounds directly on the Galois group

Starting with a finite set of punctures, construct the arithmetic
and geometric quotients by inertia and apply the trace formula.
This bounds the classes unramified outside the punctures, with no
presentation of the geometric group as an input.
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

theorem geo_normal (p : ℕ) (H : Subgroup (GK K)) [H.Normal] :
    NormalInclusion (GeometricGaloisSubgroup₇ p H).subtype := by
  refine ⟨continuous_subtype_val,Subtype.val_injective,?_⟩
  rw [Subgroup.range_subtype]
  exact ⟨fun g hg a => conj_mem_geometricSubgroup hg (Subgroup.Normal.conj_mem inferInstance
    g (ge_le hg) a)⟩

theorem geo_compact (h : IsFunctionFieldCharPrimeToEll ℓ p k K) (o : IsOpenGaloisSubgroup₂ H) :
    CompactSpace Δ := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  exact isCompact_iff_compactSpace.mp (InvariantCharactersPart03.isClosed_geometric_subgroup h o).isCompact

theorem conjugate_inertia (h : IsFunctionFieldCharPrimeToEll ℓ p k K)
    {w : ClosureValuationSubring K} (hw : w ≠ ⊤) {g : GK K} (hg : InertAt g w)
    (a : GK K) : InertAt (a*g*a⁻¹) (act a w) := by
  have m := ge_in h hw hg (Subgroup.mem_top g)
  have n := conj_mem_geometricSubgroup m (Subgroup.mem_top (a*g*a⁻¹))
  refine (in_iff h (act_ne a hw)).mpr ⟨?_,actsAsFrobeniusPow_zero_of_geometric n⟩
  rw [act_mul,act_inv,act_mul,act_iff.mpr hg.1]

theorem stable_off (h : IsFunctionFieldCharPrimeToEll ℓ p k K) (Z : ValuationSubringSet K) :
    ∀ g ∈ InertiaOff₂ Z, ∀ a, a*g*a⁻¹ ∈ InertiaOff₂ Z := by
  rintro g ⟨w,hw,m⟩ a
  exact ⟨_,of_act a hw,conjugate_inertia h hw.1 m a⟩

variable [Fact p.Prime] [Finite k] [CharP k p]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {κ : ℂ ≃+* PadicAlgCl ℓ} {ρ : Representation ℂ (GK K) V}

theorem galois_weights [CompactSpace (GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK K)))]
    (N : NormalInclusion (Γ).subtype)
    (hK : B.IsFunField k K) (hp : ℓ ≠ p) (few : Z.Finite) (pt : ∃ x ∈ Z, x ≠ ⊤)
    (a : GK K) (pow : ∀ x ∈ kSet (K := K) p, a x = x ^ Nat.card k)
    (c : PlaceContinuous κ.toRingHom ρ) (unr : ∀ g ∈ InertiaOff₂ Z, ρ g = 1)
    (pure : ∀ w, IsPlaceOff Z w → ∀ g, FrobAt g w → PureAt ρ g) :
    WeightSource (Nat.card k)
      ((N.coefficients ρ).h1 (κ := κ.toRingHom) (c.comp N.continuous) a)
      (vanishingClasses κ.toRingHom (pull ρ (Γ).subtype) {g | g.val ∈ InertiaOff₂ Z}) := by
  have h : IsFunctionFieldCharPrimeToEll ℓ p k K := ⟨Fact.out,hp,inferInstance,inferInstance,hK⟩
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have geom : InertiaOff₂ Z ⊆ (Γ).subtype.range := by
    rw [Subgroup.range_subtype]
    rintro g ⟨w,hw,m⟩
    exact ge_in h hw.1 m (Subgroup.mem_top _)
  obtain ⟨Q,U,i,s,t,τ,F,T,u,d,rfl⟩ := N.unramified_quotient geom (stable_off h Z) c unr p
  let C : AffineCurve i p :=
    { k := k
      K := K
      global := hK
      Z := Z
      few := few
      puncture := pt
      map := t
      cont := F.arith
      unr := u
      geom := s
      continuous := F.geom
      onto := F.surj
      lift := fun g => (F.commute g).symm
      generators := T }
  have coeff := compact_coefficients d
  have := C.finite_first F.target hp d coeff
  obtain ⟨b⟩ := C.frobenius hp
  have be := b.h1_bound F.target curveTheorems hp d coeff pure
  have sz : Nat.card k = p ^ b.r := b.size
  obtain ⟨y,eq⟩ := b.diff a 1 (fun x m => by rw [Nat.mul_one,← sz]; exact pow x m)
  refine F.weightSource d a ((Nat.coprime_primes Fact.out Fact.out).mpr hp) T ?_
  rw [pow_one] at eq
  change t a = _ at eq
  unfold NormalInclusion.firstRoots
  rw [eq,map_mul,F.target.h1_trivial d,mul_one]
  exact be

open Lean in
run_cmd do
  for name in [``galois_weights] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
