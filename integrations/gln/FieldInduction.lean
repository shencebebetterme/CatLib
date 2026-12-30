/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 07:15:53 +08:00
-/
import integrations.gln.RelativeBounds
import integrations.gln.GenericQuotients

/-! # Induction by the number of affine coordinates -/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.FunctionFieldLanglands
open IsLocalRing SpecializationValuationComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open scoped Classical
open HE LocalSystemEquidistribution FrobeniusDegreeDensity
open External.Companion
set_option synthInstance.maxHeartbeats 280000
namespace Relative
open Valuations SpecializationOpenStabilizer
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed
variable {k V W : Type} [Field k] [Finite k]
    {p ℓ t : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

omit [Finite k] in
theorem Comparison.finite {A : Type} [CommRing A] [IsDomain A] [Finite A] [Algebra k A] :
    Comparison k A κ ι := by
  intro V W _ _ _ _ _ _ ρ τ c d _ _ a _ _ g _ _ l x ev
  have := finite_geo (A := A)
  obtain ⟨z,rfl⟩ := adicCocycles.onto x
  have hz : z = 0 := adicCocycles.ext fun a => by
    rw [Subsingleton.elim a 1,adicCocycles.eval_one,adicCocycles.eval_one]
  exact (ev.2 (by rw [hz,map_zero])).elim

def Lines (k : Type) [Field k] (κ : ℂ ≃+* PadicAlgCl p) (ι : ℂ ≃+* PadicAlgCl ℓ) : Prop :=
  ∀ (I J : Type) [Finite I] [Finite J]
    [Algebra (MvPolynomial I k) (MvPolynomial J k)]
    [IsScalarTower k (MvPolynomial I k) (MvPolynomial J k)],
    Algebra.trdeg (MvPolynomial I k) (MvPolynomial J k) = 1 →
    ∀ (P : Projection (MvPolynomial I k) (MvPolynomial J k))
      (b : MvPolynomial J k), b ≠ 0 → DirectImages k P b κ ι

def Fixed (k : Type) [Field k] (κ : ℂ ≃+* PadicAlgCl p) (ι : ℂ ≃+* PadicAlgCl ℓ) : Prop :=
  ∀ (I : Type) [Finite I], Invariants k (MvPolynomial I k) κ ι

theorem Lines.induction (t : ℕ) [Fact t.Prime] [CharP k t] (hl : ℓ ≠ t)
    (images : Lines k κ ι) (inv : Fixed k κ ι) (J : Type) [Finite J] :
    Comparison k (MvPolynomial J k) κ ι := by
  suffices ∀ n : ℕ, ∀ (I : Type) [Finite I], Nat.card I = n →
      Comparison k (MvPolynomial I k) κ ι from @this _ J inferInstance rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n lower =>
  intro J fin eq
  subst n
  intro V W _ _ _ _ _ _ ρ τ c d pr ps b nb pair
  by_cases h : Nonempty J
  · obtain ⟨j⟩ := h
    let I := {i // i ≠ j}
    have small : Nat.card I < Nat.card J := by
      let := Fintype.ofFinite J
      let := Fintype.ofFinite I
      rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
      exact Fintype.card_subtype_lt (p := fun i => i ≠ j) (x := j) (not_not.mpr rfl)
    have ih : Comparison k (MvPolynomial I k) κ ι := lower _ small I rfl
    obtain ⟨alg,tower,⟨α⟩⟩ := isolate (k := k) j
    obtain ⟨tr,⟨P⟩⟩ := polynomial_projection α
    exact (images I J tr P b nb).field t hl ih (inv I) (polynomial_splits α P nb) c d pr ps pair
  have : IsEmpty J := not_nonempty_iff.mp h
  have : Finite (MvPolynomial J k) := Finite.of_equiv k (MvPolynomial.isEmptyRingEquiv k J).symm.toEquiv
  exact Comparison.finite c d pr ps nb pair

omit [Finite k] in
theorem Comparison.compares {J : Type} (h : Comparison k (MvPolynomial J k) κ ι)
    (b : MvPolynomial J k) (nb : b ≠ 0) : Geometric.Compares k J κ ι b := by
  intro V W _ _ _ _ _ _ ρ τ c d pr ps u v pure pure' eq
  exact h c d pr ps nb
    ⟨⟨u,v,fun g n m => eq ⟨n,m.1⟩ g m.2⟩,fun g n m => pure ⟨n,m.1⟩ g m.2,
      fun g n m => pure' ⟨n,m.1⟩ g m.2⟩

open Lean in
run_cmd do
  for name in [``DirectImages.step, ``DirectImages.field, ``Lines.induction,
      ``Comparison.compares] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end Relative
end CatLib.Frobenius.Gln
