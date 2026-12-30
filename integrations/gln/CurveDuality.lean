/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 03:16:29 +08:00
-/
import integrations.gln.InertiaPowers
import CatLib.FusionCategory.Frobenius.CoverDuality

/-! # The middle weight for parabolic classes

For a self-dual pure coefficient system on a function field,
bound the weight of an eigenclass with bounded inertia on its
extension. A finite cover makes the coefficients small. Duality
uses the residue calculation at one rational puncture.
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
variable [Fact p.Prime] [Finite k] [CharP k p]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {κ : ℂ ≃+* PadicAlgCl ℓ} {ρ : Representation ℂ (GK K) V}

theorem galois_lower [CompactSpace (GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK K)))]
    (N : NormalInclusion (Γ).subtype) (P : InvariantForm ρ)
    (z : adicCocycles κ.toRingHom (pull ρ (Γ).subtype))
    (hK : B.IsFunField k K) (hp : ℓ ≠ p) (few : Z.Finite)
    {w : ClosureValuationSubring K} (hw : below w ∈ Z) (nt : below w ≠ ⊤)
    {a : GK K} (fr : FrobAt a w)
    (card : Nat.card (IsLocalRing.ResidueField (below w)) = Nat.card k)
    (pow : ∀ x ∈ kSet (K := K) p, a x = x ^ Nat.card k)
    (c : PlaceContinuous κ.toRingHom ρ) (unr : ∀ g ∈ InertiaOff₂ Z, ρ g = 1)
    (pure : ∀ w, IsPlaceOff Z w → ∀ g, FrobAt g w → PureAt ρ g)
    {r : ℕ} (hr : 0 < r)
    (all : ∀ g : Γ, ∀ v : ClosureValuationSubring K, v ≠ ⊤ → InertAt g.val v →
      ρ (g.val^r) = 1 ∧ eval (g^r) z = 0)
    {l : ℂ} (ev : End.HasEigenvector ((N.coefficients ρ).h1 (κ := κ.toRingHom)
      (c.comp N.continuous) a) l (mkClass κ.toRingHom (pull ρ (Γ).subtype) z)) :
    middleRadius (Nat.card k) ≤ ‖l‖ := by
  have h : IsFunctionFieldCharPrimeToEll ℓ p k K := ⟨Fact.out,hp,inferInstance,inferInstance,hK⟩
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have geom : InertiaOff₂ Z ⊆ (Γ).subtype.range := by
    rw [Subgroup.range_subtype]
    rintro g ⟨w,hw,m⟩
    exact ge_in h hw.1 m (Subgroup.mem_top _)
  have kills (g : Γ) (m : g.val ∈ InertiaOff₂ Z) : eval g z = 0 := by
    have u : pull ρ (Γ).subtype g = 1 := unr _ m
    obtain ⟨v,hv,mv⟩ := m
    have e := (all g v hv.1 mv).2
    rw [eval_pow_fixed z u] at e
    exact (smul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr hr.ne')
  obtain ⟨J,off,small⟩ := N.small_extension P z hr c geom (stable_off h Z)
    (fun g m => ⟨unr _ m,kills _ m⟩)
  let H := J.toSubgroup
  let M := GeometricGaloisSubgroup₇ p H
  let f := QuotientGroup.mk' H
  have ker : f.ker = H := QuotientGroup.ker_mk' _
  let n := Nat.card (GK K ⧸ H)
  have hn : 0 < n := Nat.card_pos
  have ha : f (a^n) = 1 := by rw [map_pow]; exact pow_card_eq_one'
  have : CompactSpace M := geo_compact h (H := H) J.isOpen
  have u := geo_kernel p J.isOpen ker
  have L := geo_normal p H
  have nw : w ≠ ⊤ := fun e => nt (by rw [e]; rfl)
  obtain ⟨t,it,res⟩ := curve_residues h (H := H) J.isOpen nw
  have W := cover_weights L J.isOpen ker hK hp few hw nt a pow ha off c unr pure
  refine u.lower N L P z c hp Nat.card_pos hn hr res (primary_error hK L nw fr card it)
    (other_stable h L fr n) ?_ (fun g => small (geoInclusion p H g) (ge_le g.property)) W ev
  rintro g (rfl|⟨v,nv,_,iv⟩)
  · exact all (geoInclusion p H _) w nw it
  exact all (geoInclusion p H g) v nv iv

theorem galois_parabolic_weight [CompactSpace (GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK K)))]
    (N : NormalInclusion (Γ).subtype) (P : InvariantForm ρ)
    (z : adicCocycles κ.toRingHom (pull ρ (Γ).subtype))
    (hK : B.IsFunField k K) (hp : ℓ ≠ p) (few : Z.Finite)
    {w : ClosureValuationSubring K} (hw : below w ∈ Z) (nt : below w ≠ ⊤)
    {a : GK K} (fr : FrobAt a w)
    (card : Nat.card (IsLocalRing.ResidueField (below w)) = Nat.card k)
    (pow : ∀ x ∈ kSet (K := K) p, a x = x ^ Nat.card k)
    (c : PlaceContinuous κ.toRingHom ρ) (unr : ∀ g ∈ InertiaOff₂ Z, ρ g = 1)
    (pure : ∀ w, IsPlaceOff Z w → ∀ g, FrobAt g w → PureAt ρ g)
    {r : ℕ} (hr : 0 < r)
    (all : ∀ g : Γ, ∀ v : ClosureValuationSubring K, v ≠ ⊤ → InertAt g.val v →
      ρ (g.val^r) = 1 ∧ eval (g^r) z = 0)
    {l : ℂ} (ev : End.HasEigenvector ((N.coefficients ρ).h1 (κ := κ.toRingHom)
      (c.comp N.continuous) a) l (mkClass κ.toRingHom (pull ρ (Γ).subtype) z)) :
    ‖l‖ = middleRadius (Nat.card k) := by
  refine le_antisymm ?_ (galois_lower N P z hK hp few hw nt fr card pow c unr pure hr all ev)
  have W := galois_weights N hK hp few ⟨_,hw,nt⟩ a pow c unr pure
  have kills (g : Γ) (m : g.val ∈ InertiaOff₂ Z) : eval g z = 0 := by
    have u : pull ρ (Γ).subtype g = 1 := unr _ m
    obtain ⟨v,hv,mv⟩ := m
    have e := (all g v hv.1 mv).2
    rw [eval_pow_fixed z u] at e
    exact (smul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr hr.ne')
  have b := W.bound ⟨z,kills,rfl⟩ ev
  simpa only [pow_one] using middleRadius_pow (q := Nat.card k) (d := 1)
    (z := l) Nat.card_pos (by simpa only [pow_one] using b)

open Lean in
run_cmd do
  for name in [``galois_lower, ``galois_parabolic_weight] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
