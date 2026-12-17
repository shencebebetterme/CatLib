/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Actions.Categorical
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.FixedVectors
public import CatLib.FusionCategory.Dimension.ModuleCategory
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith

/-! # Free modules for the exceptional object 𝟙 ⊕ X₅

Proposition 8.2 of *The Morita class of the Fibonacci Hecke category of type A3*.
We extract four orthogonal unit vectors from the free-module multiplicities.
A fifth orthogonal vector of squared length two accounts for the last two
simples. Thus the ordinary matrix rank of five undercounts the simples.
-/

@[expose] public section
namespace CatLib.MoritaClassification.RankSix
open Matrix

/-- Right multiplication by `X₅`. Row `i` gives the coefficients of `Xᵢ ⊗ X₅`.
Data from He, Liu and Palcoux,
[certificates/candidate.json](https://github.com/sebastienpalcoux/morita-fib-hecke-a3/blob/06791ddc0b73d60a93c07a86489a0de0fbd4b919/certificates/candidate.json). -/
def rightX5 : Matrix (Fin 7) (Fin 7) ℕ :=
  !![0,0,0,0,0,1,0;
     0,0,0,1,0,1,2;
     0,0,0,0,1,1,2;
     0,1,0,1,1,1,2;
     0,0,1,1,1,1,2;
     1,1,1,1,1,2,4;
     0,2,2,2,2,4,9]

/-- Free-module adjunction gives the `(i,j)` entry as the multiplicity of
`Xᵢ` in `Xⱼ ⊗ (𝟙 ⊕ X₅)`. -/
def gram : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) + (rightX5 j i : ℤ)

/-- The rows represent `F₀, F₁, F₂, F₃ - F₁, F₆ - 2F₁ - 2F₂`. -/
private def extraction : Matrix (Fin 5) (Fin 7) ℤ :=
  !![1,0,0,0,0,0,0;
     0,1,0,0,0,0,0;
     0,0,1,0,0,0,0;
     0,-1,0,1,0,0,0;
     0,-2,-2,0,0,0,1]

private def assembly : Matrix (Fin 7) (Fin 5) ℤ :=
  !![1,0,0,0,0;
     0,1,0,0,0;
     0,0,1,0,0;
     0,1,0,1,0;
     0,0,1,1,0;
     1,1,1,0,0;
     0,2,2,0,1]

private def sizes : Fin 5 → ℤ := ![1,1,1,1,2]

private theorem extracted_gram : extraction * gram * extractionᵀ = diagonal sizes := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, diagonal_apply]
  revert i j
  decide +kernel

private theorem spans : (assembly * extraction - 1) * gram = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.zero_apply]
  revert i j
  decide +kernel

variable {ι : Type*} [Fintype ι]

private theorem nonzero_column (E : Matrix (Fin 5) ι ℤ)
    (orth : E * Eᵀ = diagonal sizes) (j : ι) (ne : ∃ i, E i j ≠ 0) :
    Eᵀ j ⬝ᵥ Eᵀ j = 1 := by
  classical
  have norm (i : Fin 5) : ∑ p, E i p * E i p = sizes i := by
    change (E * Eᵀ) i i = _
    rw [orth, diagonal_apply_eq]
  have bound (i : Fin 5) : E i j * E i j ≤ sizes i :=
    (Finset.single_le_sum (f := fun p => E i p * E i p)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)).trans_eq (norm i)
  by_cases unit : ∃ i, sizes i = 1 ∧ E i j ≠ 0
  · obtain ⟨i, hi, hij⟩ := unit
    have one : E i j * E i j = 1 := by
      have := bound i
      have := mul_self_pos.mpr hij
      omega
    have zero (p : ι) (hp : p ≠ j) : E i p = 0 := by
      have pair := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l => E i l * E i l)
        (Finset.subset_univ ({p,j} : Finset ι)) (fun _ _ _ => mul_self_nonneg _)
      rw [Finset.sum_insert (by simpa using hp), Finset.sum_singleton, one, norm, hi] at pair
      nlinarith
    have unique (k : Fin 5) (hk : k ≠ i) : E k j = 0 := by
      have orthogonal : ∑ p, E k p * E i p = 0 := by
        change (E * Eᵀ) k i = _
        rw [orth, diagonal_apply_ne _ hk]
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
        (fun p _ hp => by rw [zero p hp, mul_zero])] at orthogonal
      exact (mul_eq_zero.mp orthogonal).resolve_right hij
    simp only [dotProduct, transpose_apply]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun k _ hk => by
      rw [unique k hk, zero_mul]), one]
  · have zero (i : Fin 5) (hi : i ≠ 4) : E i j = 0 := by
      have h : ∀ k : Fin 5, k ≠ 4 → sizes k = 1 := by decide
      by_contra hz
      exact unit ⟨i,h i hi,hz⟩
    have nz : E 4 j ≠ 0 := by
      obtain ⟨i,hi⟩ := ne
      by_cases eq : i = 4
      · exact eq ▸ hi
      exact False.elim (hi (zero i eq))
    simp only [dotProduct, transpose_apply]
    rw [Finset.sum_eq_single_of_mem 4 (Finset.mem_univ _) (fun k _ hk => by
      rw [zero k hk, zero_mul])]
    have le : E 4 j * E 4 j ≤ 2 := bound 4
    have : -1 ≤ E 4 j ∧ E 4 j ≤ 1 := by
      constructor <;> by_contra! h <;> nlinarith
    rcases show E 4 j = -1 ∨ E 4 j = 1 by omega with h | h <;> norm_num [h]

/-- Any dominant integral multiplicity matrix with the specified Gram
matrix has six columns. The proof also allows signed multiplicities. -/
theorem card_eq_six (F : Matrix (Fin 7) ι ℤ) (h : F * Fᵀ = gram)
    (dom : ∀ j, ∃ i, F i j ≠ 0) : Fintype.card ι = 6 := by
  let E := extraction * F
  have orth : E * Eᵀ = diagonal sizes := by
    calc
      _ = extraction * (F * Fᵀ) * extractionᵀ := by simp only [E, transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [h, extracted_gram]
  have reconstruct : assembly * E = F := by
    let D := assembly * extraction - 1
    have annihilate : D * F * (D * F)ᵀ = 0 := by
      rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc D F, h, show D * gram = 0 from spans,
        Matrix.zero_mul]
    have z : D * F = 0 := by
      ext i j
      exact congr_fun (dotProduct_self_eq_zero.mp
        (show (D * F) i ⬝ᵥ (D * F) i = 0 from congrArg (fun M => M i i) annihilate)) j
    simpa [D, Matrix.sub_mul, Matrix.mul_assoc, E, sub_eq_zero] using z
  have col (j : ι) : ∃ i, E i j ≠ 0 := by
    by_contra! hz
    obtain ⟨i,hi⟩ := dom j
    apply hi
    rw [← reconstruct, Matrix.mul_apply]
    simp [hz]
  have tr : (Eᵀ * E).trace = Fintype.card ι := by
    have one (j : ι) : (Eᵀ * E) j j = 1 := nonzero_column E orth j (col j)
    simp [Matrix.trace, one]
  rw [trace_mul_comm, orth, trace_diagonal] at tr
  have sum : ∑ i, sizes i = 6 := by decide +kernel
  rw [sum] at tr
  exact_mod_cast tr.symm

noncomputable section
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction goldenRatio Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Multiplicity vector of the proposed algebra `𝟙 ⊕ X₅`. -/
def support (i : Fin 7) : ℕ := (if i = 0 then 1 else 0) + (if i = 5 then 1 else 0)

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    (e : Fin 7 ≃ SimpleClass C) (unit : (e 0).rep ≅ 𝟙_ C)
    (fusion : ∀ i j, fusionMultiplicity k (e i).rep (e 5).rep (e j).rep = rightX5 i j)
    (B : Mon C) (sep : IsSeparableAlgebraObject B.X)
    (obj : ∀ i, Module.finrank k ((e i).rep ⟶ B.X) = support i)

include unit obj in
omit [IsAlgClosed k] in
private theorem connected : Module.finrank k (𝟙_ C ⟶ B.X) = 1 :=
  (Linear.homCongr k unit.symm (Iso.refl B.X)).finrank_eq.trans (obj 0)

include unit fusion obj in
private theorem free_gram (i j : Fin 7) :
    (Module.finrank k ((e i).rep ⟶ (e j).rep ⊗ B.X) : ℤ) = gram i j := by
  let := SimpleClass.fintype k C
  have hu : Module.finrank k ((e i).rep ⟶ (e j).rep ⊗ (e 0).rep) = if i = j then 1 else 0 := by
    rw [(Linear.homCongr k (Iso.refl _) (whiskerLeftIso (e j).rep unit ≪≫ ρ_ _)).finrank_eq,
      simpleClass_hom_finrank, e.injective.eq_iff]
    by_cases hij : i = j <;> simp [hij]
  have g := hom_finrank_map_eq_sum_simples k (tensorLeft (e j).rep) (e i).rep B.X
  rw [← e.sum_comp] at g
  simp only [obj, support, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at g
  have h₅ : Module.finrank k ((e i).rep ⟶ (e j).rep ⊗ (e 5).rep) = rightX5 j i := fusion j i
  simpa [gram, hu, h₅, apply_ite] using congrArg (Nat.cast : ℕ → ℤ) g

include unit fusion sep obj in
/-- Proposition 8.2. For any separable multiplication on `𝟙 ⊕ X₅`, the
category of right modules has exactly six simple classes. -/
theorem rank_of_algebra : Nat.card (SimpleClass (RightModules B.X)) = 6 := by
  let := RightModules.finiteAbelian k B
  let := SimpleClass.fintype k (RightModules B.X)
  obtain ⟨F,hF,dom,_⟩ := Actions.RankTen.gram_of_algebra_carrier k e B sep (connected k e unit B obj)
  rw [Nat.card_eq_fintype_card]
  exact card_eq_six F (Matrix.ext fun i j =>
    (hF i j).trans (free_gram k e unit fusion B obj i j)) dom

variable (dim₁ : fusionFPDim k (e 1).rep = 1 + 3 * φ)

include unit fusion sep obj dim₁ in
/-- The regular module and the free module on `X₁` are simple. The ratio
of their dimensions is `1 + 3φ > φ³`. Thus no common scale can place all
simple dimensions in the interval `[c,cφ³]` of the regular parabolic profile. -/
theorem no_parabolic_profile (d : RightModules B.X → ℝ)
    (hd : IsModuleFPDimension (C := C) k d) (c : ℝ) (hc : 0 < c)
    (profile : ∀ Y : RightModules B.X, Simple Y → c ≤ d Y ∧ d Y ≤ c * φ ^ 3) :
    False := by
  let := RightModules.finiteAbelian k B
  let ss := RightModules.semisimple_of_fusion k sep
  let A := RightModules.regular B.X
  have simpleA : Simple A := RightModules.simple_regular_of_finrank_one k B.X (ss _)
    (connected k e unit B obj)
  let X := (e 1).rep
  have simpleF : Simple (X ⊙ₗ A) := by
    apply (ss _).simple_of_end_finrank_one k
    have adj : Module.finrank k (X ⊙ₗ A ⟶ X ⊙ₗ A) =
        Module.finrank k (X ⟶ X ⊗ B.X) :=
      (LinearAdjunction.homEquiv k (rightModuleMonad B.X).adj X (X ⊙ₗ A)).finrank_eq.symm
    rw [adj]
    have g : (Module.finrank k (X ⟶ X ⊗ B.X) : ℤ) = 1 :=
      (free_gram k e unit fusion B obj 1 1).trans (by decide +kernel)
    exact_mod_cast g
  have lower := (profile A simpleA).1
  have upper := (profile _ simpleF).2
  rw [hd.action, show fusionFPDim k X = 1 + 3 * φ from dim₁] at upper
  have gap : φ ^ 3 < 1 + 3 * φ := by
    rw [pow_succ, Real.goldenRatio_sq]
    linarith [Real.goldenRatio_sq, Real.goldenRatio_pos]
  have pos : 0 < 1 + 3 * φ := by linarith [Real.goldenRatio_pos]
  exact (not_lt_of_ge upper) (by
    rw [mul_comm c]
    exact (mul_lt_mul_of_pos_right gap hc).trans_le (mul_le_mul_of_nonneg_left lower pos.le))

include unit fusion sep obj dim₁ in
/-- Proposition 8.2, the transport step. Its remaining inputs are the
overlap identity for the transported module and the dimension bound from
parabolic induction in the rank-eight case. -/
theorem hecke_rank_four {v : Fin 29 → ℕ} (h : IsFixed v)
    (transport : exceptionalRank v = Nat.card (SimpleClass (RightModules B.X)))
    (induction : heckeRank v = 8 → ∃ d : RightModules B.X → ℝ,
      IsModuleFPDimension (C := C) k d ∧ ∃ c : ℝ, 0 < c ∧
        ∀ Y : RightModules B.X, Simple Y → c ≤ d Y ∧ d Y ≤ c * φ ^ 3) :
    heckeRank v = 4 ∧ dualRank v = 8 := by
  have six := transport.trans (rank_of_algebra k e unit fusion B sep obj)
  rcases h.exceptionalRank_six_iff.mp six with rfl | rfl
  · obtain ⟨d,hd,c,hc,profile⟩ := induction (rank_table 3).1
    exact False.elim (no_parabolic_profile k e unit fusion B sep obj dim₁ d hd c hc profile)
  · exact ⟨(rank_table 1).1, (rank_table 1).2.1⟩

end
end CatLib.MoritaClassification.RankSix
