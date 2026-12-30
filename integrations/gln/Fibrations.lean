/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:21:57 +08:00
-/
import integrations.gln.OpenCompanions
import integrations.gln.RigidityGeometry

/-! # Frobenius divisibility from special-fiber geometry

This version of the reduction uses no representation-theoretic
hypothesis on the arithmetic side. All the tests in a chosen model
are specified before the representations and embeddings.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External External.Companion Filter
set_option backward.isDefEq.respectTransparency false

variable {G B V : Type} [Group G] [Group B] [TopologicalSpace B]
  {φ : B ≃ₜ* B} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {p ℓ t : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [Fact t.Prime]
  {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ} {S : Set G} {r : ℕ}

variable [IsTopologicalGroup B] [CompactSpace B] [TotallyDisconnectedSpace B]
  {A : ArithmeticAction φ} {X : FrobeniusPoints A.Total}

/-- Two coefficient primes and a residue characteristic. Each tower
can be chosen independently. -/
structure Fibrations (A : ArithmeticAction φ) (X : FrobeniusPoints A.Total)
    (p ℓ t : ℕ) [Fact p.Prime] : Prop where
  construction : OpenConstruction X.forward p ℓ
  openGroup : ∃ q : ℕ, 1 < q ∧ RigidityGeometry A.embed X.forward t q

theorem Fibrations.realized [Group.FG G] {s : G →* B}
    (h : Fibrations A X p ℓ t) (d : DenseRange s) (hp : p ≠ t) (hl : ℓ ≠ t) :
    RealizedTests V κ ι A X := by
  obtain ⟨q,hq,g⟩ := h.openGroup
  exact h.construction.realized d (g.carries hp hl hq)

/-- For each prescribed extension degree and coefficient prime, seek
models at unboundedly many auxiliary and reduction primes. -/
def Models (S : Set G) (r e ℓ : ℕ) : Prop :=
  ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime),
    ∃ᶠ t : ℕ in atTop, ∃ (B : ProfiniteGrp) (s : geometric S r →* B) (φ : B ≃ₜ* B),
      t.Prime ∧ Continuous s ∧ Function.Surjective s ∧ OnCovers t s ∧
      ∀ A : ArithmeticAction (frobeniusPower φ e),
        ∃ X : FrobeniusPoints A.Total, Fibrations A X p ℓ t

theorem Models.input [Group.FG G] (h : Models S r (period V S r) ℓ) : RigidInput V ι S r := by
  refine h.mono fun p ⟨hp,u⟩ => ?_
  obtain ⟨κ⟩ := padic_iso p
  refine ⟨hp,κ,(u.and_eventually ((eventually_gt_atTop p).and
    (eventually_gt_atTop ℓ))).mono ?_⟩
  rintro t ⟨⟨P,s,φ,ht,c,surj,covers,tests⟩,a,b⟩
  have : Fact t.Prime := ⟨ht⟩
  refine ⟨P,s,φ,ht,c,surj,covers,fun A => ?_⟩
  obtain ⟨X,hX⟩ := tests A
  have g : Comparison t s := ⟨ht,c,surj,covers.retains⟩
  exact ⟨X,hX.realized g.dense a.ne b.ne⟩

open ColoredBraid Sphere in
/-- Special-fiber models for the colored braid groups in the paper. -/
def ConfigurationModels : Prop :=
  ∀ {I : Type 1} {n : ℕ}, 4 ≤ n → ∀ (w : Fin n → I) (r e ℓ : ℕ),
    0 < r → 0 < e → ℓ.Prime → Models (twists (stabilizer w)) r e ℓ

theorem ConfigurationModels.periodic (h : ConfigurationModels) : Sphere.PeriodicRigid := by
  intro I n hn w V _ _ _ ρ d test r hr adm words F v hv ℓ prime m ι a
  have := stabilizer_fg w
  exact (h hn w r _ ℓ hr (period_pos V _ r) prime.out).input

theorem theorem11_of_fibrations (arithmetic : ConfigurationModels) (three : RemainingCenterBraids)
    (sec : ∀ r, 3 ≤ r → PentagonTests r)
    (inj : ∀ n r, 6 ≤ n → 3 ≤ r → RemainingBoundary n r) : Palcoux.Theorem11 :=
  Palcoux.theorem11_standard_of_remaining (Sphere.PeriodicRigid.localBounds arithmetic.periodic)
    three sec inj

open Lean in
run_cmd do
  for name in [``Fibrations.realized, ``Models.input, ``ConfigurationModels.periodic,
      ``theorem11_of_fibrations] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
