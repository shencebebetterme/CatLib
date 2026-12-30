/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 01:06:12 +08:00
-/
import integrations.gln.InertiaTransfer
import integrations.gln.Main
import CatLib.FusionCategory.Frobenius.InertiaWeights
import CatLib.FusionCategory.Frobenius.GeometricQuotient
import AnabelianGeometry.Foundations.GaloisRepresentations.Unipotence.InertiaFrobenius

/-! # Weight zero at an omitted finite-inertia place

Purity on the open curve controls every lift of geometric Frobenius at
a puncture of bounded inertia. A finite regular twist recovers the
missing eigenvalues from the inertia invariants in gln's local factor.
Neither geometric irreducibility nor an a priori comparison of local
systems at the removed place is needed.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open MultisetOfRthRoots LocalFactorRoots FormalCombinationPowerSums
open External.Companion Module FrobeniusOnCocyclesPart06 PuncturedLineFrobeniusOrbits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {ka K V : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
  {l p : ℕ} [Fact l.Prime] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {S : Finset (P ka K)} {κ : ℂ ≃+* PadicAlgCl l} {ρ : Representation ℂ (GK K) V}

theorem LocalFactors.pure_at (facts : LocalFactors) (hK : B.IsFunField ka K)
    (hl : (l : ka) ≠ 0) (c : PlaceContinuous κ.toRingHom ρ) (d : determinantFinite ρ)
    (a : OpenPure S ρ) {v : P ka K} {r : ℕ} (hr : 0 < r)
    (kill : ∀ g ∈ (places ka K).inertia v, ρ (g^r) = 1)
    {x : GK K} (hx : x ∈ (places ka K).frobenius v) : PureAt ρ x := by
  by_cases hv : v ∈ S
  swap
  · exact a.pure v hv x hx
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  obtain ⟨N,sub,det⟩ := PlaceContinuous.torsion_cover (κ := κ) c hr
  let f := QuotientGroup.mk' N.toSubgroup
  have ko : IsOpen (f.ker : Set (GK K)) := by unfold f; rw [QuotientGroup.ker_mk']; exact N.isOpen
  have k (g) : f g = 1 ↔ g ∈ N := QuotientGroup.eq_one_iff _
  have off : ∀ w ∉ S, (places ka K).Unramified f w :=
    fun w hw y hy => (k _).mpr (sub _ (a.outside w hw y hy))
  have tc := regularTwist.cont f c ko
  obtain ⟨sq,hsq⟩ := IsAlgClosed.exists_pow_nat_eq (Nat.card ka : PadicAlgCl l)
    (show 0 < 2 by decide)
  have w := facts.roots ka K l sq _ hK hl hsq (localSystem tc) S _
    κ.symm.toRingHom ((a.twist off).weights hK hl ⟨v,hv⟩ tc) v
  obtain ⟨Y,hy⟩ := w.1.exists
  have bd := w.2 _ hy
  obtain ⟨s,g,hs,hg,n,b,M,inj,rg,inter,rfl⟩ := hy
  obtain ⟨t,ht,z,hz,rfl⟩ := hx
  obtain ⟨u,rfl⟩ := InfinitelyManyPlacesLemmas.conj t s (ht.trans hs.symm)
  have e : IsConj z⁻¹ (u * z * u⁻¹)⁻¹ := isConj_iff.mpr ⟨u,by simp [mul_assoc]⟩
  refine PureAt.conj (PureAt.of_bound d ?_) e.symm
  have same : (g⁻¹)⁻¹ * (u * z * u⁻¹)⁻¹ ∈ InertiaGroupAt (act u t) := by
    rw [inv_inv,mem_inertiaGroupAt_iff]
    exact inertAt_mul_inv_of_frobAt (frobAt_conj₂ u hz) hg
  apply regularTwist.weight_bound κ f _ _ same b M inj _ inter (fun y m => (bd y m).2)
  · intro y hy hyf
    exact det y ((k _).mp hyf) (kill y ⟨_,hs,mem_inertiaGroupAt_iff.mp hy⟩)
  intro y
  apply (rg y).trans
  simp only [mem_inertiaGroupAt_iff]
  rfl

variable {U Q : Type} [Group U] [TopologicalSpace U] [Group Q] {X : Set U}

/-- Start at the open tests and allow specialization along punctured
curves. Iterating permits flags of boundary strata. No test curve used
for this purpose has to surject onto the whole space. -/
inductive BoundaryPoint (p : ℕ) (X : Set U) : U → Prop where
  | direct {x} : x ∈ X → BoundaryPoint p X x
  | conj {x y} : BoundaryPoint p X x → IsConj x y → BoundaryPoint p X y
  | pow {x} {n : ℕ} : 0 < n → BoundaryPoint p X x → BoundaryPoint p X (x^n)
  | root {x} {n : ℕ} : 0 < n → BoundaryPoint p X (x^n) → BoundaryPoint p X x
  | curve {k J : Type} [Field k] [Finite k] [CharP k p] [Field J] [Algebra k J]
      (global : B.IsFunField k J) (u : GK J →* U) (cont : Continuous u) (cut : Finset (P k J))
      (off : ∀ v ∉ cut, (places k J).Unramified u v)
      (images : ∀ v ∉ cut, ∀ g ∈ (places k J).frobenius v, BoundaryPoint p X (u g))
      {v : P k J} {r : ℕ} (hr : 0 < r) (kill : ∀ g ∈ (places k J).inertia v, u (g^r) = 1)
      {g : GK J} (hg : g ∈ (places k J).frobenius v) : BoundaryPoint p X (u g)

theorem BoundaryPoint.pure [Fact p.Prime] (hp : l ≠ p) {π : Representation ℂ U V}
    (c : PlaceContinuous κ.toRingHom π) (d : determinantFinite π)
    (a : ∀ x ∈ X, PureAt π x) {x : U} (h : BoundaryPoint p X x) : PureAt π x := by
  induction h with
  | direct m => exact a _ m
  | conj _ e ih => exact ih.conj e
  | pow n _ ih => exact ih.pow n
  | root n _ ih => exact PureAt.of_pow n ih
  | @curve k J _ _ _ _ _ global u cont cut off _ v r hr kill g hg ih =>
    have hl : (l : k) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff k p]
      exact fun e => hp (((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp e).symm)
    refine curveTheorems.factors.pure_at global hl (c.comp cont) (d.pull u)
      (S := cut) ⟨?_,ih⟩ hr ?_ hg
    · intro w hw z hz
      change π (u z) = 1
      rw [off w hw z hz,map_one]
    intro z hz
    change π (u (z^r)) = 1
    rw [kill z hz,map_one]

open Lean in
run_cmd do
  for name in [``regularTwist.weight_bound, ``PureAt.of_bound,
      ``LocalFactors.pure_at, ``BoundaryPoint.pure] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
