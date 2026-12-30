/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:20:28 +08:00
-/
import integrations.gln.SphereWeights
import integrations.gln.DetectingCurves
import integrations.gln.BoundaryWeights

/-! # Transfer of rigidity from geometric presentations

No representations occur in the two test conditions. The open tests
give a presentation before imposing powers of meridians, a tower of
fibers and boundary Frobenius elements. Detection can use different
curves for the different finite quotients or one test sphere.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {Q U V : Type} [Group Q] [Group U] [TopologicalSpace Q] [TopologicalSpace U]
  {k : Q →* U} {X : Set U} {p q ℓ m : ℕ}

/-- The test sphere can be different from the curves in the tower. -/
def DetectingSphere (k : Q →* U) (X : Set U) (p q : ℕ) (a : U) : Prop :=
  ∃ (I : Type) (_ : Finite I) (M H : ProfiniteGrp.{0}) (l : M →* H)
    (u : M →* Q) (v : H →* U) (G : FrobeniusMap l k u v) (S : SpherePresentation I M p)
    (z : H) (n : ℕ), (∃ b, v z = k b * a) ∧ 0 < n ∧
      G.source.Peripheral z S.punctures q ∧ (∀ x ∈ S.punctures, u (x^n) = 1) ∧
      CurveCover l (v ⁻¹' {x | BoundaryPoint p X x}) p q z

/-- Either type of test suffices to detect a nonzero deformation. -/
def Detection (k : Q →* U) (X : Set U) (p q : ℕ) (a : U) : Prop :=
  DetectingCurves k X p q a ∨ DetectingSphere k X p q a

/-- Geometric tests for transfer of rigidity, with residue characteristic
`p` and field size `q`. The open tests use arithmetic Frobenius. The
companion construction uses its inverse. -/
def RigidityGeometry (k : Q →* U) (X : Set U) (p q : ℕ) : Prop :=
  ∃ (B A : ProfiniteGrp.{0}) (j : B →* A) (s : B →* Q) (t : A →* U)
    (F : FrobeniusMap j k s t) (D : Set B) (r : ℕ) (E : Set (A × ℕ)) (a : A),
    PowerKernel s D r ∧ (∀ x d, (x,d) ∈ E → (t x)⁻¹ ∈ X) ∧
    (∀ x ∈ D, ∃ b, F.source.action a x = b*x^q*b⁻¹ ∧ BoundaryPoint p X (t ((j b)⁻¹*a))⁻¹) ∧
    CohomologyTower p q j E a ∧ Detection k X p q (t a)

variable [T2Space Q] [CompactSpace Q] [IsTopologicalGroup Q] [TotallyDisconnectedSpace Q]
  [T2Space U] [IsTopologicalGroup U]
  [Fact p.Prime] [Fact ℓ.Prime] [Fact m.Prime]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ι : ℂ ≃+* PadicAlgCl ℓ} {μ : ℂ ≃+* PadicAlgCl m}

theorem RigidityGeometry.carries (hp : ℓ ≠ p) (ht : m ≠ p) (hq : 1 < q)
    (h : RigidityGeometry k X p q) : CarriesRigidity V k X ι μ := by
  obtain ⟨B,A,j,s,t,F,D,r,E,a,kernel,pts,per,tower,test⟩ := h
  rcases test with test | test
  · intro ρ τ c d eq rigid
    have comp : F.source.ComparesFirst ι.toRingHom μ.toRingHom E a (middleRadius q) :=
      tower.compares (κ := ι) (ι := μ) hp ht (Nat.zero_lt_of_lt hq) F.source
    have := F.finite_target pts comp c d eq
    refine test.rigid F.target ht d
      (F.exclude_middle_of_pure a kernel hq pts ?_ comp c d eq rigid)
    intro x hx
    obtain ⟨b,e,m⟩ := per x hx
    exact ⟨b,e,m.pure hp c.cont c.det c.pure⟩
  obtain ⟨I,fin,M,H,l,u,v,G,S,z,n,same,hn,f,kill,cover⟩ := test
  have cop : m.Coprime p :=
    (Nat.coprime_primes (Fact.out : m.Prime) (Fact.out : p.Prime)).mpr ht
  intro ρ τ c d eq rigid
  have := finite_adicH1 (φ := μ.toRingHom) (α := pull (pull (τ.linHom τ) v) l)
    S.dense ((G.cont d.cont.linHom).comp G.source.continuous)
  refine F.rigidity_of_pure G S cop a kernel hq pts ?_
    (tower.compares (κ := ι) (ι := μ) hp ht (Nat.zero_lt_of_lt hq) F.source)
    z same hn f kill c d eq rigid ?_
  · intro x hx
    obtain ⟨b,e,m⟩ := per x hx
    exact ⟨b,e,m.pure hp c.cont c.det c.pure⟩
  apply cover.bound G.source ht (G.cont d.cont.linHom)
  exact fun x hx => (BoundaryPoint.pure ht d.cont d.det d.pure (x := v x) hx).adjoint

open Lean in
run_cmd do
  for name in [``CurveCover.bound, ``FrobeniusMap.rigidity_of_pure, ``RigidityGeometry.carries] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
