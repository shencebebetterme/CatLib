/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 20:27:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ArithmeticWeights
import CatLib.FusionCategory.Frobenius.BraidedFieldOrbit
import CatLib.NumberTheory.ComplexStabilizer
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! # A common number field from determination in bounded degrees

Use the low-degree argument of Esnault and Kerz, §6
(https://arxiv.org/pdf/1208.0128), directly on a single trace function.
Absolute purity supplies pointwise algebraicity. To get a common
number field it suffices to rule out a first change under conjugation
in arbitrarily large degree.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Set Filter Topology

variable {A V : Type} [Group A] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ A V} {X : FrobeniusPoints A}

theorem AbsolutelyPureAt.algebraic {x : A} (h : AbsolutelyPureAt ρ x) :
    IsIntegral ℚ (character ρ x) := by
  unfold character
  rw [End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits (ρ x).charpoly)]
  apply IsIntegral.multiset_sum
  intro z hz
  exact (ColoredBraid.algebraic_of_bounded_conjugates z 1 fun σ => (h z hz σ).le).isIntegral

omit [FiniteDimensional ℂ V] in
theorem character_conj (ρ : Representation ℂ A V) {x y : A} (h : IsConj x y) :
    character ρ x = character ρ y := by
  obtain ⟨a,rfl⟩ := isConj_iff.mp h
  unfold character
  rw [map_mul ρ,map_mul ρ,LinearMap.trace_mul_comm ℂ _ (ρ a⁻¹),← mul_assoc,← map_mul ρ,
    inv_mul_cancel,map_one ρ,one_mul]

/-- The rational point lists see every forward test, up to conjugation. -/
def FrobeniusPoints.Exhaustive (X : FrobeniusPoints A) : Prop :=
  ∀ x ∈ X.forward, ∃ n : ℕ, 0 < n ∧ ∃ y ∈ X.points n, IsConj y x

/-- A conjugate of a trace function cannot start differing from it
in sufficiently large degree. -/
def FrobeniusPoints.Determined (X : FrobeniusPoints A) (f : A → ℂ) : Prop :=
  ∀ᶠ n in atTop, ∀ σ : ℂ ≃ₐ[ℚ] ℂ,
    (∀ m : ℕ, 0 < m → m < n → ∀ y ∈ X.points m, σ (f y) = f y) →
    ∀ x ∈ X.points n, σ (f x) = f x

theorem FrobeniusPoints.trace_field (cover : X.Exhaustive)
    (pure : ∀ x ∈ X.forward, AbsolutelyPureAt ρ x)
    (det : X.Determined (character ρ)) :
    ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧ ∀ x ∈ X.forward, character ρ x ∈ E := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 det
  let D := ⋃ m ∈ Ioo 0 N, {y | y ∈ X.points m}
  have fd : D.Finite := (finite_Ioo 0 N).biUnion fun m _ => (X.points m).finite_toSet
  have sub : D ⊆ X.forward := by
    intro x hx
    obtain ⟨m,h,mem⟩ := mem_iUnion₂.mp hx
    exact X.mem m h.1 _ mem
  let S := character ρ '' D
  have : Finite S := (fd.image (character ρ)).to_subtype
  let E := IntermediateField.adjoin ℚ S
  have e : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨x,hx,rfl⟩
    exact (pure x (sub hx)).algebraic)
  refine ⟨E,e,fun x hx => mem_of_stabilizer E (pure x hx).algebraic ?_⟩
  intro σ fix
  have step (n : ℕ) (hn : 0 < n) (y : A) (hy : y ∈ X.points n) :
      σ (character ρ y) = character ρ y := by
    induction n using Nat.strong_induction_on generalizing y with
    | h n ih =>
      rcases lt_or_ge n N with u|u
      · exact fix _ (IntermediateField.subset_adjoin _ _
          ⟨y,mem_iUnion₂.mpr ⟨n,⟨hn,u⟩,hy⟩,rfl⟩)
      exact hN n u σ (fun m hm l z hz => ih m l hm z hz) y hy
  obtain ⟨n,hn,y,hy,g⟩ := cover x hx
  rw [← character_conj ρ g]
  exact step n hn y hy

end CatLib.Frobenius.External.Companion
