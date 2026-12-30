/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 06:13:31 +08:00
-/
import integrations.gln.DivisorCenters
import integrations.gln.InertiaRelations
import AnabelianGeometry.Foundations.Valuations.Specialization.Centre
import CatLib.FusionCategory.Frobenius.ResidueDegrees

/-! # Wild inertia and Frobenius at divisors

The finite-orbit and principal-unit arguments of gln's
`WildInertia/WildIsProP` and `Cusps/InertiaLemmas` work over
a ground field of arbitrary transcendence degree. We use these
arguments after refining the valuation at a point on its center.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.FunctionFieldLanglands
open IsLocalRing SpecializationValuationComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open scoped Classical
namespace Valuations
open External.Companion External.Companion.Affine.NormalExtension
set_option synthInstance.maxHeartbeats 300000
open SpecializationOpenStabilizer HE LocalSystemEquidistribution SpecializationCoordinateChart

variable {K : Type} [Field K] {t : ℕ} [Fact t.Prime]

theorem primary_of_wild (t : ℕ) [Fact t.Prime] [CharP K t] {W : ValuationSubring (Cl K)}
    {g : GK K} (hg : IsWildInertia g W) : Primary t g := by
  have : CharP (Cl K) t := charP_of_injective_algebraMap (algebraMap K (Cl K)).injective t
  have step (x : Cl K) : ∃ n : ℕ, (g ^ (t ^ n)) x = x := by
    obtain ⟨m,hm,e⟩ := exists_closureAut_pow_apply_eq_of_isAlgebraic
      (inferInstanceAs (Algebra.IsAlgebraic K (Cl K))) g x
    obtain ⟨n,r,hr,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : m ≠ 0) t
      (Fact.out : t.Prime).one_lt.ne'
    have nz : r ≠ 0 := by rintro rfl; simp at eq; omega
    refine ⟨n,apply_eq_of_isPrincipalUnitCondition_of_pow_apply_eq t W
      (isPrincipalUnitCondition_pow W hg.2 _) (n := r) (by omega) ?_ ?_⟩
    · rwa [Ne,CharP.cast_eq_zero_iff (Cl K) t]
    rw [← pow_mul,← eq]
    exact e
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds _
  apply (primary_iff _).mpr
  intro N
  obtain ⟨S,fin,u⟩ := (krullTopology_mem_nhds_one_iff K (Cl K) N).mp
    (N.isOpen.mem_nhds N.one_mem)
  choose n hn using fun i => step ((Module.finBasis K S i : S) : Cl K)
  refine ⟨∑ i, n i,u ?_⟩
  change _ ∈ S.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  apply fixes_intermediateField_of_fixes_finBasis S
  intro i
  have le : n i ≤ ∑ j, n j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [← Nat.add_sub_cancel' le,pow_add,pow_mul]
  exact algEquiv_pow_apply_eq_of_apply_eq _ _ (hn i) _

variable {k R : Type} [Field k] [Finite k] [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] {d : R} {g : FractionFieldGaloisGroup R}

/-- The full point test, including inertia at degree zero. -/
def At (k : Type) [Field k] [Algebra k R] (d : R) (n : ℕ) (g : FractionFieldGaloisGroup R) : Prop :=
  ∃ z : R →ₐ[k] AlgebraicClosure k, z d ≠ 0 ∧ Frb z n g

omit [Finite k] in
theorem at_point (W : ValuationSubring (FractionFieldClosure R))
    (hw : IsValuationCenteredAtZeroLocus d W) {n : ℕ}
    (e : ∀ x ∈ W, W.valuation (g x - x ^ (Nat.card k ^ n)) < 1) : At k d n g := by
  have := centre_isPrime₂ W hw.1
  obtain ⟨z,ph,hz,a,b⟩ := pt (ka := k) (kb := AlgebraicClosure k) (ctr W hw.1) d
    (by rw [mem_centre_iff₂]; exact hw.2.not_lt)
  refine ⟨z,hz,ph,a,fun x y h => ?_⟩
  rw [← sub_eq_zero,← map_pow,← map_sub]
  exact b _ ((mem_centre_iff₂ _ _ _).mpr (by
    simpa [← h] using e _ (ab_mem hw.1 x.property)))

def Divisor (d : R) (g : FractionFieldGaloisGroup R) : Prop :=
  ∃ (W : ValuationSubring (FractionFieldClosure R))
    (h : ∀ r : R, algebraMap R _ r ∈ W), reduce W h d ≠ 0 ∧
    (RingHom.ker (reduce W h)).IsPrincipal ∧ InertAt g W


/-- A divisor of the smooth open has a genuine Frobenius test on that
open, acting by the cyclotomic power modulo a pro-characteristic error. -/
theorem Divisor.relation (k : Type) [Field k] [Finite k] [Algebra k R]
    [Algebra.FiniteType k R] (t : ℕ) [Fact t.Prime] [CharP k t]
    [UniqueFactorizationMonoid R] (m : Divisor d g) :
    At k d 0 g ∧ ∃ (n : ℕ+) (a : FractionFieldGaloisGroup R), At k d n a ∧
      Primary t ((g ^ (Nat.card k ^ n.val))⁻¹ * (a*g*a⁻¹)) := by
  obtain ⟨W,h,nz,p,s,v⟩ := m
  obtain ⟨T,fin,mem,unit,inn⟩ := finite_flag (K := FractionRing R) W h k p d nz
  obtain ⟨u,w⟩ := inn g.toRingEquiv s v
  have : Finite (ResidueField (below T)) := fin
  have cen : IsValuationCenteredAtZeroLocus d T :=
    (centred_iff_inv_mem (fun e => nz (by rw [e,map_zero])) T).mpr ⟨mem,unit⟩
  refine ⟨at_point T cen (by intro x hx; rw [pow_zero,pow_one]; exact w x hx),?_⟩
  have : CharP R t := charP_of_injective_algebraMap (algebraMap k R).injective t
  have : CharP (FractionRing R) t :=
    charP_of_injective_algebraMap (IsFractionRing.injective R (FractionRing R)) t
  let i : k →+* ResidueField (below T) := (residue (below T)).comp
    ((algebraMap k (FractionRing R)).codRestrict (below T) (valuation_mem _ _))
  obtain ⟨n,card⟩ := relative_degree i
  obtain ⟨a,r,e⟩ := exists_frobenius_algClosure_pow_card T 1
  simp only [pow_one,card] at e
  exact ⟨n,a,at_point T cen e,primary_of_wild t
    (isWildInertia_pow_inv_mul_frobenius_conj (g := g) (φ := a) u w r e)⟩

end Valuations
open Lean in
run_cmd do
  for name in [``Valuations.arc_valuation, ``Valuations.principal_below, ``Valuations.Divisor.relation] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
