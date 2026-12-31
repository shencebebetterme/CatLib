/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:43:09 +08:00
-/
import integrations.gln.TameInertiaGenerator
import CatLib.FusionCategory.Frobenius.QuasiRigid.TameLocalWeight
import integrations.gln.BoundaryWeights
import integrations.gln.GaloisWeights

/-! # The norm bound on inertia invariants at a puncture

Every lift of inverse Frobenius acts on the fixed space with eigenvalues
of norm at most one. No assumption on the order of inertia is needed.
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
  {ρ : Representation ℂ (GK K) V}

variable {t : ClosureValuationSubring K} {z : GK K} {v : P ka K}

open scoped Matrix

theorem LocalFactors.fixed_at (facts : LocalFactors) (hK : B.IsFunField ka K)
    (hl : (l : ka) ≠ 0) (c : PlaceContinuous κ.toRingHom ρ)
    (a : OpenPure S ρ) (ht : below t = v.val) (hz : FrobAt z t) :
    FixedBound ρ (InertiaGroupAt t) z⁻¹ := by
  intro x d fix hx
  by_cases m : v ∈ S
  swap
  · have pu := a.pure _ m _ ⟨t,ht,z,hz,rfl⟩
    exact (pu _ ((Polynomial.mem_roots (ρ _).charpoly_monic.ne_zero).mpr
      ((End.hasEigenvalue_iff_isRoot_charpoly _ _).mp (eigenvalue_of_vector hx)))).le
  obtain ⟨sq,hsq⟩ := IsAlgClosed.exists_pow_nat_eq (Nat.card ka : PadicAlgCl l)
    (show 0 < 2 by decide)
  have w := facts.roots ka K l sq _ hK hl hsq (localSystem c) S _
    κ.symm.toRingHom (a.weights hK hl ⟨v,m⟩ c) v
  obtain ⟨Y,hy⟩ := w.1.exists
  have bd := w.2 _ hy
  obtain ⟨s,g,hs,hg,n,b,M,inj,rg,inter,rfl⟩ := hy
  obtain ⟨u,rfl⟩ := InfinitelyManyPlacesLemmas.conj t s (ht.trans hs.symm)
  let I := InertiaGroupAt (act u t)
  have same : (g⁻¹)⁻¹ * (u * z * u⁻¹)⁻¹ ∈ I := by
    rw [inv_inv,mem_inertiaGroupAt_iff]
    exact inertAt_mul_inv_of_frobAt (frobAt_conj₂ u hz) hg
  obtain ⟨_,_,hB,_⟩ := exists_bs_and_card_eq_pow hK hl
  have nt : t ≠ ⊤ := by
    rintro rfl
    exact v.2.2 (ht.symm.trans below_top_eq_top)
  have mu : ρ u x ∈ (pull ρ I.subtype).invariants := by
    rw [Representation.mem_invariants]
    intro r
    have e := conjugate_inertia hB (act_ne u nt) (mem_inertiaGroupAt_iff.mp r.property) u⁻¹
    rw [act_inv,inv_inv] at e
    have a := fix _ (mem_inertiaGroupAt_iff.mpr e)
    rw [map_mul,map_mul,End.mul_apply,End.mul_apply] at a
    exact (ρ.self_inv_apply u _).symm.trans (congrArg (ρ u) a)
  have ev : ρ (u*z*u⁻¹)⁻¹ (ρ u x) = d • ρ u x := by
    rw [mul_inv_rev,mul_inv_rev,inv_inv,map_mul,map_mul,Module.End.mul_apply,
      Module.End.mul_apply,ρ.inv_self_apply,End.mem_eigenspace_iff.mp hx.1,map_smul]
  have im (y) : y ∈ Set.range b.mulVec ↔
      ∀ h ∈ I, matrixPlace V κ (ρ h) *ᵥ y = y := by
    apply (rg y).trans
    simp only [I,mem_inertiaGroupAt_iff]
    rfl
  obtain ⟨y,ey⟩ := (matrixPlace.fixed_iff κ I b im _).mp mu
  have ny : y ≠ 0 := by
    rintro rfl
    rw [Matrix.mulVec_zero] at ey
    have f : ρ u x = 0 := (vectorPlace V κ).injective (ey.symm.trans (map_zero _).symm)
    exact hx.2 (by rw [← ρ.inv_self_apply u x,f,map_zero])
  apply matrixPlace.bound_power κ M (n := 1) one_pos (fun w m => (bd w m).2) ny
  apply inj
  rw [← matrixPlace.inertia_power κ I b M im inter same,ey,← vectorPlace_apply,pow_one,
    ev,map_smulₛₗ,Matrix.mulVec_smul,pow_one,ey]
  rfl

open Lean in
run_cmd do
  for name in [``LocalFactors.fixed_at] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
