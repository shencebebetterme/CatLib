/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:23:20 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.GlobalDimension
public import CatLib.FusionRing.Dimension.FPDimIntegrality
public import CatLib.NumberTheory.TotalPositivity
public import Mathlib.Analysis.Matrix.PosDef
import all CatLib.FusionCategory.Dimension.GlobalDimension

/-! # Conjugates of squared norms (EGNO 7.21.14)

The signed multiplicity matrices used in the nonvanishing proof have the
same dimension vector for the two transpose actions. A squared norm is
therefore an eigenvalue of an integral Gram matrix. Only this polynomial
relation needs to pass to a complex embedding.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter

open CategoryTheory Matrix Polynomial
open scoped Classical Matrix ComplexOrder

variable (k : Type*) [Field k] [CharZero k]

/-- Nonzero eigenvalues of integral Gram matrices are totally positive,
even when the scalar field itself does not embed in the complex numbers. -/
theorem gramEigenvalue_totallyPositive {ι : Type*} [Fintype ι] (M : Matrix ι ι ℤ)
    (v : ι → k) (hv : v ≠ 0) (x : k) (hx : x ≠ 0)
    (he : (Int.castRingHom k).mapMatrix (M * Mᵀ) *ᵥ v = x • v) :
    IsTotallyPositiveAlgebraic x ∧ IsIntegral ℤ x := by
  let G := M * Mᵀ
  have root : aeval x G.charpoly = 0 :=
    (PositiveBasis.spectrum_integer_matrix G x).mp
      ((mem_spectrum_iff_mulVec_eigen _ _).mpr ⟨v, hv, he⟩)
  have int : IsIntegral ℤ x := ⟨_, G.charpoly_monic, root⟩
  have mem : x ∈ algebraicClosure ℚ k := mem_algebraicClosure_iff'.mpr (int.tower_top (A := ℚ))
  refine ⟨⟨mem, fun σ => ?_⟩, int⟩
  let y : algebraicClosure ℚ k := ⟨x, mem⟩
  have eq : aeval y G.charpoly = 0 :=
    Subtype.ext ((aeval_algHom_apply ((algebraicClosure ℚ k).val.restrictScalars ℤ)
      y G.charpoly).symm.trans root)
  have ev : σ y ∈ spectrum ℂ (G.map (Int.castRingHom ℂ)) := by
    apply (PositiveBasis.spectrum_integer_matrix G _).mpr
    exact (aeval_algHom_apply (σ.restrictScalars ℤ) y G.charpoly).trans (by rw [eq, map_zero])
  let A := M.map (Int.castRingHom ℂ)
  have pos : (G.map (Int.castRingHom ℂ)).PosSemidef := by
    have tr : Mᵀ.map (Int.castRingHom ℂ) = Aᴴ := by ext; simp [A]
    rw [show G = M * Mᵀ from rfl, Matrix.map_mul, tr]
    exact posSemidef_self_mul_conjTranspose A
  rw [pos.isHermitian.spectrum_eq_image_range] at ev
  obtain ⟨_, ⟨i, rfl⟩, e⟩ := ev
  refine ⟨_, lt_of_le_of_ne (pos.eigenvalues_nonneg i) ?_, e.symm⟩
  intro h
  have yn : σ y ≠ 0 := (map_ne_zero σ).mpr (fun hy => hx (congrArg Subtype.val hy))
  exact yn (e.symm.trans (by rw [← h]; rfl))

variable [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)

/-- Each simple squared norm is a totally positive algebraic integer.
Neither a pivot nor an embedding of the ground field is required. -/
theorem squaredNormOfIso_totallyPositive (i : SimpleClass C) :
    IsTotallyPositiveAlgebraic (squaredNormOfIso k (s i)) ∧ IsIntegral ℤ (squaredNormOfIso k (s i)) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  obtain ⟨d, M, hn, _, hs, hl, hr⟩ := dimension_matrices k s
  rw [hs i]
  refine gramEigenvalue_totallyPositive k (M i) d (fun e => hn i (congrFun e i))
    _ (pow_ne_zero _ (hn i)) ?_
  rw [map_mul, ← mulVec_mulVec, hr, mulVec_smul, hl, smul_smul, pow_two]

/-- The contribution of the tensor unit is one. Subtracting it leaves
a nonnegative real number in every complex embedding of the algebraic part.
It is strictly positive if there is a second simple class. -/
theorem categoricalDimOfIso_sub_one_totallyNonnegative :
    ∃ h : categoricalDimOfIso k s - 1 ∈ algebraicClosure ℚ k,
      ∀ σ : algebraicClosure ℚ k →ₐ[ℚ] ℂ,
        ∃ t : ℝ, 0 ≤ t ∧ (Nontrivial (SimpleClass C) → 0 < t) ∧
          σ ⟨categoricalDimOfIso k s - 1, h⟩ = (t : ℂ) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let u := fusionUnitClass (C := C) k
  let a (i : SimpleClass C) : algebraicClosure ℚ k :=
    ⟨squaredNormOfIso k (s i), (squaredNormOfIso_totallyPositive k s i).1.choose⟩
  let x := ∑ i ∈ Finset.univ.erase u, a i
  have val : (x : k) = categoricalDimOfIso k s - 1 := by
    unfold categoricalDimOfIso
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u), unit_norm k, add_sub_cancel_right]
    simp [x, a]
  have mem : categoricalDimOfIso k s - 1 ∈ algebraicClosure ℚ k := val ▸ x.property
  refine ⟨mem, fun σ => ?_⟩
  choose t ht e using fun i => (squaredNormOfIso_totallyPositive k s i).1.choose_spec σ
  refine ⟨∑ i ∈ Finset.univ.erase u, t i, Finset.sum_nonneg fun i _ => (ht i).le, ?_, ?_⟩
  · intro h
    obtain ⟨j, hj⟩ := exists_ne u
    exact Finset.sum_pos (fun i _ => ht i) ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩
  rw [show (⟨_, mem⟩ : algebraicClosure ℚ k) = x from Subtype.ext val.symm]
  simp only [x, map_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => e i

end CatLib.FusionCenter
