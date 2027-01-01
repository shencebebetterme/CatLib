/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:03:14 +08:00
-/
import CatLib.FusionCategory.Frobenius.QuasiRigid.DetectedRigidity
import integrations.gln.AffineLocalWeight

/-! # Testing parabolic rigidity on finite covers and curves
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open adicCocycles
variable {Q U V W : Type} [Group Q] [Group U] [Group W] [TopologicalSpace Q]
  [TopologicalSpace U] [TopologicalSpace W] {i : Q →* U} {j : W →* Q}
  {X : Set U} {p q ℓ : ℕ} {a : U} {D : Set Q}

/-- The map j can pass through the ordered cover. The constants of a
detecting curve are allowed to vary with the finite quotient. -/
def ParabolicCurves (i : Q →* U) (j : W →* Q) (X : Set U) (D : Set Q)
    (p q : ℕ) (a : U) : Prop :=
  ∀ N : OpenNormalSubgroup W, ∃ (k K : Type) (_ : Field k) (_ : Finite k) (_ : CharP k p)
    (_ : Field K) (_ : Algebra k K), B.IsFunField k K ∧
    ∃ (n : ℕ) (t : GK K →* U)
      (s : GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK K)) →* W)
      (Z : ValuationSubringSet K) (b : GK K), 0 < n ∧ Nat.card k = q^n ∧
      Continuous s ∧ Continuous t ∧ (∀ g, t g.val = i (j (s g))) ∧ FullMod N s ∧
      Z.Finite ∧ (∀ x ∈ kSet (K := K) p, b x = x ^ Nat.card k) ∧
      (∃ g, t b = i g * a^n) ∧ (∀ g ∈ InertiaOff₂ Z, t g = 1) ∧
      (∀ v, IsPlaceOff Z v → ∀ g, FrobAt g v → ∃ x ∈ X, IsConj (t g)⁻¹ x) ∧
      ∀ g, g.val ∈ InertiaOff₂ (∅ : ValuationSubringSet K) → Covered D (j (s g))

variable [CompactSpace W] [T2Space W] [IsTopologicalGroup W] [TotallyDisconnectedSpace W]
  [CompactSpace Q] [T2Space U] [IsTopologicalGroup U] [Fact p.Prime] [Fact ℓ.Prime]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {κ : ℂ ≃+* PadicAlgCl ℓ} {ρ : Representation ℂ U V}

theorem ParabolicCurves.rigid (h : ParabolicCurves i j X D p q a)
    (R : NormalInclusion i) (cj : Continuous j) (fi : j.range.FiniteIndex)
    (hp : ℓ ≠ p) (c : PlaceContinuous κ.toRingHom ρ) (P₀ : InvariantForm ρ)
    (pure : ∀ x ∈ X, PureAt ρ x)
    [FiniteDimensional ℂ (adicH1 κ.toRingHom (pull ρ i))]
    (upper : R.Below c a (middleRadius q)) :
    LocalRigid κ.toRingHom (pull ρ i) D := by
  obtain ⟨N,d⟩ := R.local_test cj fi c
  obtain ⟨k,K,_,_,_,_,_,global,n,t,s,Z,b,hn,size,u,v,eq,m,few,pow,⟨g,same⟩,unr,pts,loc⟩ := h N
  have field : IsFunctionFieldCharPrimeToEll ℓ p k K :=
    ⟨Fact.out,hp,inferInstance,inferInstance,global⟩
  let M := GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK K))
  have : CompactSpace M := geo_compact field (H := ⊤) isOpen_univ
  let L := geo_normal p (⊤ : Subgroup (GK K))
  let Y := {x : M | x.val ∈ InertiaOff₂ (∅ : ValuationSubringSet K)}
  have st : ∀ x ∈ Y, L.action b⁻¹ x ∈ Y := by
    intro x hx
    change M.subtype (L.action b⁻¹ x) ∈ InertiaOff₂ (∅ : ValuationSubringSet K)
    rw [L.conjugate]
    exact stable_off field _ _ hx _
  have above : R.Below c (t b) (middleRadius (Nat.card k)) := by
    rw [same,size]
    exact upper.power hn
  have rigid : LocalRigid κ.toRingHom (pull ρ i) ((j.comp s) '' Y) := by
    apply d L s t u v eq m b Y (middleRadius (Nat.card k)) st above
    intro l w hw ev
    refine le_of_eq (galois_parabolic L (P₀.pullForm t) w global hp few pow
      (c.comp v) ?_ ?_ ?_ ev).symm
    · intro y hy
      change ρ (t y) = 1
      rw [unr y hy,map_one]
    · intro y hy z hz
      obtain ⟨x,hx,conj⟩ := pts y hy z hz
      have r := ((pure x hx).conj conj.symm).inv
      rw [inv_inv] at r
      exact r
    intro y w nt hv
    exact hw y ⟨w,⟨nt,by simp⟩,hv⟩
  apply localRigid_iff.mpr
  intro z localZ
  apply localRigid_iff.mp rigid z
  rintro _ ⟨x,m,rfl⟩
  exact (loc x m).exactAt (c.comp R.continuous) localZ

open Lean in
run_cmd do
  for name in [``ParabolicCurves.rigid] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
