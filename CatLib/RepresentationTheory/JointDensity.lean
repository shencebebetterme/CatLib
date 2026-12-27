/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:56:40 +08:00
-/
module

public import CatLib.RepresentationTheory.SpecialUnitaryOrbit
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Unitary.Span
public import Mathlib.LinearAlgebra.TensorProduct.Matrix
public import Mathlib.RepresentationTheory.Irreducible

/-! # Irreducibility from joint special unitary density

Unitary matrices span the full matrix algebra. Removing the determinant
by a scalar does not affect that span. Products of the resulting special
unitaries therefore span every elementary matrix on the tensor product.
-/

@[expose] public section
namespace CatLib
open Matrix Module
open scoped Kronecker

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]

open scoped Matrix.Norms.L2Operator in
/-- Special unitary matrices span all complex matrices. -/
theorem span_specialUnitary (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Submodule.span ℂ (specialUnitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) = ⊤ := by
  apply top_unique
  rw [← CStarAlgebra.span_unitary (Matrix ι ι ℂ), Submodule.span_le]
  intro U hU
  obtain ⟨z, hz, hu⟩ := exists_smul_specialUnitary (show U ∈ unitaryGroup ι ℂ from hU)
  simpa only [inv_smul_smul₀ hz, SetLike.mem_coe] using
    (Submodule.span ℂ (specialUnitaryGroup ι ℂ : Set (Matrix ι ι ℂ))).smul_mem z⁻¹
      (Submodule.subset_span hu)

/-- The Kronecker products of independent special unitaries span every matrix. -/
theorem eq_top_of_mem_kronecker_specialUnitary (S : Submodule ℂ (Matrix (ι × κ) (ι × κ) ℂ))
    (h : ∀ A ∈ specialUnitaryGroup ι ℂ, ∀ B ∈ specialUnitaryGroup κ ℂ, A ⊗ₖ B ∈ S) :
    S = ⊤ := by
  have all (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) : A ⊗ₖ B ∈ S := by
    have ha : A ∈ Submodule.span ℂ (specialUnitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) := by
      rw [span_specialUnitary]; trivial
    have hb : B ∈ Submodule.span ℂ (specialUnitaryGroup κ ℂ : Set (Matrix κ κ ℂ)) := by
      rw [span_specialUnitary]; trivial
    induction ha using Submodule.span_induction with
    | zero => rw [zero_kronecker]; exact S.zero_mem
    | add _ _ _ _ x y => rw [add_kronecker]; exact S.add_mem x y
    | smul c _ _ x => rw [smul_kronecker]; exact S.smul_mem c x
    | mem A ha =>
      induction hb using Submodule.span_induction with
      | zero => rw [kronecker_zero]; exact S.zero_mem
      | add _ _ _ _ x y => rw [kronecker_add]; exact S.add_mem x y
      | smul c _ _ x => rw [kronecker_smul]; exact S.smul_mem c x
      | mem B hb => exact h A ha B hb
  apply Submodule.eq_top_iff'.mpr
  intro M
  induction M using Matrix.induction_on' with
  | h_zero => exact S.zero_mem
  | h_add _ _ h₁ h₂ => exact S.add_mem h₁ h₂
  | h_std_basis i j c =>
    simpa only [single_kronecker_single, mul_one] using
      all (Matrix.single i.1 j.1 c) (Matrix.single i.2 j.2 1)

variable {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V]

/-- If the image spans every matrix, no invariant subspace is proper and nonzero. -/
theorem isIrreducible_of_span_toMatrix (ρ : Representation ℂ G V)
    (b : Basis ι ℂ V)
    (h : Submodule.span ℂ (Set.range fun g => LinearMap.toMatrix b b (ρ g)) = ⊤) :
    ρ.IsIrreducible := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have : Nontrivial V := ⟨b i, 0, b.ne_zero i⟩
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
  · intro e
    exact bot_ne_top (show (⊥ : Submodule ℂ V) = ⊤ from congrArg Subrepresentation.toSubmodule e)
  by_cases he : W.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.toSubmodule_injective he)
  right
  apply Subrepresentation.toSubmodule_injective
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
  have acts (A : Matrix ι ι ℂ) : (LinearMap.toMatrix b b).symm A x ∈ W.toSubmodule := by
    have ha : A ∈ Submodule.span ℂ (Set.range fun g => LinearMap.toMatrix b b (ρ g)) := by
      rw [h]; trivial
    induction ha using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨g, rfl⟩ := hM
      rw [LinearEquiv.symm_apply_apply]
      exact W.apply_mem_toSubmodule g hx
    | zero => rw [map_zero]; exact W.toSubmodule.zero_mem
    | add _ _ _ _ x y => rw [map_add]; exact W.toSubmodule.add_mem x y
    | smul c _ _ x => rw [map_smul]; exact W.toSubmodule.smul_mem c x
  apply Submodule.eq_top_iff'.mpr
  intro y
  obtain ⟨f, hf⟩ := Projective.exists_dual_eq_one ℂ hx0
  simpa only [LinearEquiv.symm_apply_apply, LinearMap.smulRight_apply, hf, one_smul]
    using acts (LinearMap.toMatrix b b (f.smulRight y))

/-- Independent special unitary factors in the closure imply irreducibility
of a representation on the tensor space. -/
theorem isIrreducible_of_joint_specialUnitary (ρ : Representation ℂ G V)
    (b : Basis (ι × κ) ℂ V)
    (h : ∀ A ∈ specialUnitaryGroup ι ℂ, ∀ B ∈ specialUnitaryGroup κ ℂ,
      A ⊗ₖ B ∈ closure (Set.range fun g => LinearMap.toMatrix b b (ρ g))) :
    ρ.IsIrreducible := by
  refine isIrreducible_of_span_toMatrix ρ b (eq_top_of_mem_kronecker_specialUnitary _ ?_)
  intro A hA B hB
  exact closure_minimal Submodule.subset_span
    (Submodule.closed_of_finiteDimensional _) (h A hA B hB)

variable {W U : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]

/-- Joint density can be checked on the matrices of the two factors.
The conclusion is stated on any equivalent representation. -/
theorem isIrreducible_of_joint_specialUnitary_tprod {ρ : Representation ℂ G V}
    {σ : Representation ℂ G W} {τ : Representation ℂ G U} (e : (ρ.tprod σ).Equiv τ)
    (a : Basis ι ℂ V) (b : Basis κ ℂ W)
    (h : ∀ A ∈ specialUnitaryGroup ι ℂ, ∀ B ∈ specialUnitaryGroup κ ℂ,
      A ⊗ₖ B ∈ closure (Set.range fun g =>
        LinearMap.toMatrix a a (ρ g) ⊗ₖ LinearMap.toMatrix b b (σ g))) :
    τ.IsIrreducible := by
  let c := a.tensorProduct b
  let d := c.map e.toLinearEquiv
  refine isIrreducible_of_joint_specialUnitary τ d ?_
  have eq (g : G) : LinearMap.toMatrix d d (τ g) =
      LinearMap.toMatrix a a (ρ g) ⊗ₖ LinearMap.toMatrix b b (σ g) := by
    refine Eq.trans (b := LinearMap.toMatrix c c ((ρ.tprod σ) g)) ?_
      (TensorProduct.toMatrix_map a b a b _ _)
    ext i j
    have eg : e.toLinearEquiv ((ρ.tprod σ) g (c j)) = τ g (e.toLinearEquiv (c j)) :=
      LinearMap.congr_fun (e.isIntertwining' g) _
    simp only [LinearMap.toMatrix_apply, d, Basis.map_apply, ← eg, Basis.map_repr,
      LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  simp_rw [eq]
  exact h

end CatLib
