/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:00:06 +08:00
-/
import integrations.gln.CurveComparison
import CatLib.FusionCategory.Frobenius.SimpleAdjoint
import Lean.Util.CollectAxioms

/-! # Rigidity and punctured curve presentations

The comparison on an affine curve requires no weight assumptions.
For a geometrically irreducible system the invariant endomorphisms
give one copy of the trivial character. Cancel this from the virtual
spectrum given by the trace formula. The resulting first cohomology
comparison applies to the full geometric group of the open curve.

A curve merely mapping onto a configuration space does not give this
presentation of its geometric group.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory Module

namespace AffineCurve

variable {A M V : Type} [Group A] [TopologicalSpace A] [Group M] [TopologicalSpace M]
  {p ℓ t : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [Fact t.Prime]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {κ : ℂ ≃+* PadicAlgCl ℓ} {ι : ℂ ≃+* PadicAlgCl t}
  {ρ τ : Representation ℂ A V} {i : M →* A} {D : Set A} (C : AffineCurve i p)

/-- The tests include every geometric Frobenius of this curve. -/
def Tested (D : Set A) : Prop :=
  ∀ s : ClosureValuationSubring C.K, IsPlaceOff C.Z s →
    ∀ g, FrobAt g s → C.map g⁻¹ ∈ D

omit [Fact p.Prime] in
theorem adjoint_matches (tests : C.Tested D)
    (h : ∀ x ∈ D, (ρ x).charpoly = (τ x).charpoly) :
    C.Matches (ρ.linHom ρ) (τ.linHom τ) := by
  intro s hs g hg n _
  have m := h _ (tests s hs g hg)
  rw [map_inv] at m
  have b := inverse_of_charpoly m
  rw [inv_inv] at b
  rw [adjoint_character,adjoint_character,← inv_pow]
  unfold character
  simp only [map_pow ρ,map_pow τ,powers_of_charpoly m,powers_of_charpoly b]

variable [T2Space M] [CompactSpace M] [T2Space A] [IsTopologicalGroup A]
  (N : NormalInclusion i)

theorem adjoint_comparison (hp : ℓ ≠ p) (ht : t ≠ p) (tests : C.Tested D)
    (c : PlaceContinuous κ.toRingHom ρ) (e : FiniteCoefficients κ (ρ.linHom ρ))
    (d : PlaceContinuous ι.toRingHom τ) (f : FiniteCoefficients ι (τ.linHom τ))
    (a : (pull ρ i).IsIrreducible) (b : (pull τ i).IsIrreducible)
    (h : ∀ x ∈ D, (ρ x).charpoly = (τ x).charpoly)
    (F : C.Constants)
    [FiniteDimensional ℂ (adicH1 κ.toRingHom (pull (ρ.linHom ρ) i))]
    [FiniteDimensional ℂ (adicH1 ι.toRingHom (pull (τ.linHom τ) i))] :
    (C.h1 N c.linHom F).charpoly = (C.h1 N d.linHom F).charpoly := by
  have eq := C.comparison N hp ht c.linHom e d.linHom f (C.adjoint_matches tests h) F
  unfold h0 at eq
  rw [N.adjoint_polynomial a,N.adjoint_polynomial b] at eq
  exact charpoly_of_roots (add_left_cancel eq).symm

variable {G : Type} [Group G] [Group.FG G] {φ : M ≃ₜ* M} {B : ArithmeticAction φ}

variable (V κ ι) in
theorem carries [IsTopologicalGroup M] {s : G →* M}
    (d : DenseRange s) (L : AffineCurve B.embed p)
    (hp : ℓ ≠ p) (ht : t ≠ p) {Y : Set B.Total} (tests : L.Tested Y) :
    CarriesRigidity V B.embed Y κ ι := by
  intro π σ a b h
  have e := finiteCoefficients d B a.cont.linHom
  have f := finiteCoefficients d B b.cont.linHom
  have := L.finite_first B.inclusion hp a.cont.linHom e
  have := L.finite_first B.inclusion ht b.cont.linHom f
  obtain ⟨F⟩ := L.frobenius hp
  have m := L.adjoint_comparison B.inclusion hp ht tests a.cont e b.cont f a.irr b.irr h F
  rw [rigidOn_iff_dimension,rigidOn_iff_dimension,dimension_of_charpoly m]
  exact id

end AffineCurve

open Lean in
run_cmd do
  for name in [``AffineCurve.points_equal, ``AffineCurve.finite_first, ``AffineCurve.comparison,
      ``AffineCurve.adjoint_comparison, ``AffineCurve.carries] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
