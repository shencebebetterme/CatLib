/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 03:23:13 +08:00
-/
import integrations.gln.CurveDuality
import CatLib.FusionCategory.Frobenius.FiniteDetection
import CatLib.FusionCategory.Frobenius.InertiaWeights

/-! # Rigidity detected on curves hitting finite quotients

The curve can depend on the finite quotient. No presentation or
generators of its geometric fundamental group are required. Use
a rational puncture and the residue calculation on its finite covers.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G
open FunctionFieldLanglands ProductFormulaTraceTheory
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open HE HR Module adicCocycles

variable {Q U V : Type} [Group Q] [Group U] [TopologicalSpace Q] [TopologicalSpace U]
  {i : Q →* U} {X : Set U} {p q ℓ : ℕ} {a : U}

/-- Galois maps realizing the tests for finite quotients of Q. -/
def DetectingCurves (i : Q →* U) (X : Set U) (p q : ℕ) (a : U) : Prop :=
  ∃ (k K : Type) (_ : Field k) (_ : Finite k) (_ : CharP k p)
    (_ : Field K) (_ : Algebra k K), B.IsFunField k K ∧ Nat.card k = q ∧
    ∀ N : OpenNormalSubgroup Q, ∃ (t : GK K →* U)
      (s : GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK K)) →* Q)
      (Z : ValuationSubringSet K) (w : ClosureValuationSubring K) (b : GK K),
      Continuous s ∧ Continuous t ∧ (∀ g, t g.val = i (s g)) ∧ FullMod N s ∧
      Z.Finite ∧ below w ∈ Z ∧ below w ≠ ⊤ ∧ FrobAt b w ∧
      Nat.card (IsLocalRing.ResidueField (below w)) = Nat.card k ∧
      (∀ x ∈ kSet (K := K) p, b x = x ^ Nat.card k) ∧ (∃ g, t b = i g * a) ∧
      (∀ g ∈ InertiaOff₂ Z, t g = 1) ∧
      (∀ v, IsPlaceOff Z v → ∀ g, FrobAt g v → ∃ x ∈ X, IsConj (t g)⁻¹ x) ∧
      ∃ r : ℕ, 0 < r ∧ ∀ v : ClosureValuationSubring K, v ≠ ⊤ →
        ∀ g, InertAt g v → t (g^r) = 1

variable [CompactSpace Q] [T2Space Q] [IsTopologicalGroup Q] [TotallyDisconnectedSpace Q]
  [T2Space U] [IsTopologicalGroup U] [Fact p.Prime] [Fact ℓ.Prime]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {κ : ℂ ≃+* PadicAlgCl ℓ} {ρ : Representation ℂ U V}

theorem DetectingCurves.lower (h : DetectingCurves i X p q a) (R : NormalInclusion i)
    (hp : ℓ ≠ p) (c : PlaceContinuous κ.toRingHom ρ) (P : InvariantForm ρ)
    (pure : ∀ x ∈ X, PureAt ρ x)
    {l : ℂ} {x : adicH1 κ.toRingHom (pull ρ i)}
    (ev : End.HasEigenvector ((R.coefficients ρ).h1 (κ := κ.toRingHom)
      (c.comp R.continuous) a) l x) :
    middleRadius q ≤ ‖l‖ := by
  obtain ⟨k,K,_,_,_,_,_,global,rfl,test⟩ := h
  have field : IsFunctionFieldCharPrimeToEll ℓ p k K :=
    ⟨Fact.out,hp,inferInstance,inferInstance,global⟩
  let M := GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK K))
  have : CompactSpace M := geo_compact field (H := ⊤) isOpen_univ
  obtain ⟨z,rfl⟩ := adicCocycles.onto x
  obtain ⟨N,detect⟩ := R.detect (j := M.subtype) c z ev
  obtain ⟨t,s,Z,w,b,u,v,eq,m,few,hw,nt,fr,card,pow,same,unr,pts,r,hr,kill⟩ := test N
  have L := geo_normal p (⊤ : Subgroup (GK K))
  obtain ⟨y,van,e⟩ := detect L s t u v eq m b same
  have d : PlaceContinuous κ.toRingHom (pull ρ t) := c.comp v
  refine galois_lower L (P.pullForm t) y global hp few hw nt fr card pow d ?_ ?_ hr ?_ e
  · intro g hg
    change ρ (t g) = 1
    rw [unr g hg,map_one]
  · intro V hv g hg
    obtain ⟨x,hx,conj⟩ := pts V hv g hg
    have r := ((pure x hx).conj conj.symm).inv
    rw [inv_inv] at r
    exact r
  intro g V nv hv
  have f := kill V nv _ hv
  refine ⟨(congrArg ρ f).trans (map_one _),van _ (R.injective ?_)⟩
  rw [← eq,map_one]
  exact f

theorem DetectingCurves.rigid (h : DetectingCurves i X p q a) (R : NormalInclusion i)
    (hp : ℓ ≠ p) (d : PureSimple i X κ ρ)
    [FiniteDimensional ℂ (adicH1 κ.toRingHom (pull (ρ.linHom ρ) i))]
    (b : R.Below d.cont.linHom a (middleRadius q)) :
    RigidOn i κ ρ := by
  rw [RigidOn,pull_linHom,continuousRigid_iff]
  by_contra ne
  have : Nontrivial (adicH1 κ.toRingHom (pull (ρ.linHom ρ) i)) :=
    Submodule.nontrivial_iff_ne_bot.mpr ne
  obtain ⟨l,e⟩ := End.exists_eigenvalue ((R.coefficients (ρ.linHom ρ)).h1
    (κ := κ.toRingHom) (d.cont.linHom.comp R.continuous) a)
  obtain ⟨x,hx⟩ := e.exists_hasEigenvector
  exact (b hx).not_ge (h.lower R hp d.cont.linHom (traceForm ρ)
    (fun g hg => (d.pure g hg).adjoint) hx)

open Lean in
run_cmd do
  for name in [``DetectingCurves.lower, ``DetectingCurves.rigid] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
