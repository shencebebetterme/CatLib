/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:20:28 +08:00
-/
module

public import CatLib.Modular.FusionOperators
public import CatLib.LinearAlgebra.ProjectiveIntertwining
public import CatLib.Modular.ProjectiveCongruenceOver

/-! # Recovering the projective modular representation by intertwining
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Matrix
open scoped Classical MatrixGroups
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C) (hm : r.IsModular k)
local notation "I" => SimpleClass C
local notation "N" => labelMatrix (C := C) k
local notation "H" => hopfDiagonal k r

open Matrix.ProjGenLinGroup
local notation "P" => onOperators (AlgEquiv.refl : Matrix I I k ≃ₐ[k] Matrix I I k)
local notation "R" => ribbonProjectiveRepresentationOver k r hm
local notation "t" => twistScalar k r

/-- Conjugating a fusion matrix by the diagonal of inverse twists
multiplies each channel by the ratio of its input and output twists. -/
def twistedFusionMatrix (i : I) : Matrix I I k :=
  Matrix.of fun a b => (t a)⁻¹ * (N i) a b * t b

include hm

theorem conjugate_fusion_S (i : I) : P (R ModularGroup.S) (N i) = H i := by
  rw [ribbonProjectiveRepresentationOver_S,onOperators_mk_iff]
  exact sMatrix_mul_fusionMatrix_over k r i

theorem conjugate_hopf_S (i : I) : P (R ModularGroup.S) (H i) = N (fusionDualClass k i) := by
  rw [ribbonProjectiveRepresentationOver_S,onOperators_mk_iff]
  exact sMatrix_mul_hopfDiagonal_over k r i

theorem conjugate_fusion_T (i : I) :
    P (R ModularGroup.T) (N i) = twistedFusionMatrix k r i := by
  rw [ribbonProjectiveRepresentationOver_T,onOperators_mk_iff]
  change diagonal (fun a : I => (t a)⁻¹) * N i =
    twistedFusionMatrix k r i * diagonal (fun a : I => (t a)⁻¹)
  ext a b
  have ht : t b ≠ 0 := (Vafa.twistUnit k r b).ne_zero
  rw [diagonal_mul,mul_diagonal,twistedFusionMatrix,of_apply,mul_assoc _ (t b),
    mul_inv_cancel₀ ht,mul_one]

theorem conjugate_hopf_T (i : I) : P (R ModularGroup.T) (H i) = H i := by
  rw [ribbonProjectiveRepresentationOver_T,onOperators_mk_iff]
  change diagonal (fun a : I => (t a)⁻¹) * H i = H i * diagonal (fun a : I => (t a)⁻¹)
  rw [hopfDiagonal,diagonal_mul_diagonal,diagonal_mul_diagonal]
  simp [mul_comm]

/-- The action on the two Verlinde families determines a projective class. -/
theorem projective_eq_of_fusionOperators {g h : PGL(I,k)}
    (hn : ∀ i, P g (N i) = P h (N i)) (hh : ∀ i, P g (H i) = P h (H i)) : g = h := by
  apply eq_of_onOperators _ (adjoin_fusionOperators k r hm)
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact hn i
  · exact hh i

/-- The projective modular representation is uniquely determined by
the intertwining rules, without specifying any lift or scalar. -/
theorem ribbonProjectiveRepresentationOver_iff_intertwines (ρ : SL(2,ℤ) →* PGL(I,k)) :
    ρ = R ↔ (∀ i, P (ρ ModularGroup.S) (N i) = H i) ∧
      (∀ i, P (ρ ModularGroup.S) (H i) = N (fusionDualClass k i)) ∧
      (∀ i, P (ρ ModularGroup.T) (N i) = twistedFusionMatrix k r i) ∧
      (∀ i, P (ρ ModularGroup.T) (H i) = H i) := by
  constructor
  · rintro rfl
    exact ⟨conjugate_fusion_S k r hm,conjugate_hopf_S k r hm,
      conjugate_fusion_T k r hm,conjugate_hopf_T k r hm⟩
  · rintro ⟨a,b,c,e⟩
    apply ModularGroupPresentation.hom_ext
    · exact projective_eq_of_fusionOperators k r hm
        (fun i => (a i).trans (conjugate_fusion_S k r hm i).symm)
        (fun i => (b i).trans (conjugate_hopf_S k r hm i).symm)
    · exact projective_eq_of_fusionOperators k r hm
        (fun i => (c i).trans (conjugate_fusion_T k r hm i).symm)
        (fun i => (e i).trans (conjugate_hopf_T k r hm i).symm)

/-- If one label generates the fusion algebra, only that label and
its Hopf-link diagonal are needed. -/
theorem adjoin_fusion_pair {a : I}
    (gen : ∀ i, N i ∈ Algebra.adjoin k {N a}) :
    Algebra.adjoin k {N a,H a} = ⊤ := by
  let B := Algebra.adjoin k {N a,H a}
  let φ := P (R ModularGroup.S)
  have h₁ : Algebra.adjoin k {N a} ≤ B :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (Algebra.subset_adjoin (by simp)))
  have h₂ : Algebra.adjoin k {N a} ≤ B.comap φ.toAlgHom := by
    refine Algebra.adjoin_le (Set.singleton_subset_iff.mpr ?_)
    change φ (N a) ∈ B
    rw [show φ (N a) = H a from conjugate_fusion_S k r hm a]
    exact Algebra.subset_adjoin (by simp)
  refine top_unique ?_
  rw [← adjoin_fusionOperators k r hm]
  apply Algebra.adjoin_le
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact h₁ (gen i)
  · change H i ∈ B
    rw [← conjugate_fusion_S k r hm]
    exact h₂ (gen i)

end CatLib.FusionCenter
