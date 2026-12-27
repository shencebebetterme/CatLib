/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:49:42 +08:00
-/
module
public import CatLib.TensorCategory.Premodular

public import CatLib.Modular.HopfLinkCharacters
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import CatLib.Modular.Verlinde.Diagonalization.Theorems
public import CatLib.FusionCategory.Grothendieck.TableRingEquiv
public import CatLib.LinearAlgebra.ProportionalRows
public import CatLib.TensorCategory.Pivotal.PivotalIntegrality

/-! # Algebraic orthogonality and the categorical Verlinde formula

For a ribbon fusion category over an algebraically closed field, each normalized
row of the Hopf-link matrix is a ring character. Its pairing with the dimension
character vanishes unless it is the vacuum row. This gives the square of the
S-matrix without an embedding into ℂ or a positivity hypothesis (EGNO §§8.13–14).
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter

open CategoryTheory MonoidalCategory Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [BraidedCategory C] (r : RibbonStructure C)

local notation "L" => SimpleClass C
local notation "S" => r.sMatrix k
local notation "u" => fusionUnitClass (C := C) k
local notation "N" => fusionMultiplicity k

local notation "d" => ribbonSimpleDimensionOver k r

omit [IsAlgClosed k] in
/-- The unit row of the unnormalized matrix is the dimension character. -/
theorem sMatrix_vacuum_over (i : L) : S u i = d i := by
  rw [← ribbonTrace_id_eq_ribbonSimpleDimensionOver]
  let := AdmitsFusion.ofExisting k C
  exact (TensorCategory.sMatrix_unit_left k r.θ i).trans
    (TensorCategory.endScalar_eq_unitEndEquiv k _)

/-- Spherical duality preserves the dimension of a simple class. -/
theorem ribbonSimpleDimension_dual_over (i : L) : d (fusionDualClass k i) = d i := by
  let p := r.toBraidingTwist.toPivotal
  let e := fusionDualClassRepIso k i
  exact congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm
    ((pivotalDimension_iso p e).trans (r.isSpherical i.rep).symm)

variable [ft : Fintype (SimpleClass C)]
local notation "D" => ∑ a : L, d a ^ 2

/-- EGNO 8.13.11. The simple character values are integral over ℤ. -/
theorem hopfLinkRatio_isIntegral_over (i j : L) : IsIntegral ℤ (S i j / d i) := by
  let : Module.Finite ℤ (GrothendieckRing C) := Module.Finite.of_basis (simpleBasis (C := C) k)
  rw [← ribbonTrace_id_eq_ribbonSimpleDimensionOver, ← hopfLinkCharacter_simple_over]
  exact (IsIntegral.of_finite ℤ (GrothendieckRing.of j.rep)).map
    (hopfLinkCharacterOver k r i).toIntAlgHom

/-- The product form is the input to diagonalization of all the fusion matrices. -/
theorem sMatrix_product_factored_over (a i j : L) :
    S a i * S a j = d a * ∑ l : L, (N i.rep j.rep l.rep : k) * S a l := by
  let := AdmitsFusion.ofExisting k C
  rw [← ribbonScalarDim_rep]
  exact TensorCategory.sMatrix_mul_sMatrix k r.θ r.isRibbonTwist.1 a i j

/-- EGNO 8.13.10. A Hopf-link row multiplies according to the actual tensor
multiplicities, with one factor of the row dimension. -/
theorem sMatrix_product_over (a i j : L) :
    S a i * S a j = ∑ l : L, (N i.rep j.rep l.rep : k) * S a l * d a := by
  rw [sMatrix_product_factored_over, mul_comm, Finset.sum_mul]

/-- With inputs in columns of the fusion matrices, the rows of `S` are left
eigenvectors even before modularity is imposed. -/
theorem sMatrix_mul_fusionMatrix_over (i : L) :
    S * (Nat.castRingHom k).mapMatrix (fusionMatrix k i.rep) =
      diagonal (fun a => S a i / d a) * S :=
  _root_.ModularData.S_mul_fusionMatrix
    («N» := fun i j l : L => N i.rep j.rep l.rep)
    (sMatrix_product_factored_over k r) (ribbonSimpleDimensionOver_ne_zero k r) i

variable (hm : r.IsModular k)
include hm

omit [IsAlgClosed k] in
/-- Nonsingularity for any enumeration of the simple labels. -/
theorem isUnit_sMatrix_over : IsUnit S := by
  exact ((TensorCategory.isModular_iff_isUnit_sMatrix k r.θ).mp hm).2

/-- EGNO 8.14.5 in CatLib's column convention. Conjugation by `S` diagonalizes
every fusion matrix in the same basis. -/
theorem fusionMatrix_conjugation_over (i : L) :
    S * (Nat.castRingHom k).mapMatrix (fusionMatrix k i.rep) * S⁻¹ =
      diagonal (fun a => S a i / d a) :=
  _root_.ModularData.S_mul_fusionMatrix_mul_inv
    («N» := fun i j l : L => N i.rep j.rep l.rep)
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sMatrix_over k r hm))
    (sMatrix_product_factored_over k r) (ribbonSimpleDimensionOver_ne_zero k r) i

/-- The characteristic polynomial includes the multiplicities of the
normalized Hopf-link eigenvalues, even when several of them coincide. -/
theorem fusionMatrix_charpoly_over (i : L) :
    ((Nat.castRingHom k).mapMatrix (fusionMatrix k i.rep)).charpoly =
      ∏ a : L, (Polynomial.X - Polynomial.C (S a i / d a)) :=
  _root_.ModularData.charpoly_fusionMatrix
    («N» := fun i j l : L => N i.rep j.rep l.rep)
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sMatrix_over k r hm))
    (sMatrix_product_factored_over k r) (ribbonSimpleDimensionOver_ne_zero k r) i

/-- R566. Fusion by a simple has precisely the normalized Hopf-link
eigenvalues in the given field. -/
theorem fusionMatrix_spectrum_over (i : L) :
    spectrum k ((Nat.castRingHom k).mapMatrix (fusionMatrix k i.rep)) =
      Set.range fun a => S a i / d a :=
  _root_.ModularData.spectrum_fusionMatrix
    («N» := fun i j l : L => N i.rep j.rep l.rep)
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sMatrix_over k r hm))
    (sMatrix_product_factored_over k r) (ribbonSimpleDimensionOver_ne_zero k r) i

/-- Normalized rows give distinct characters of the actual Grothendieck ring. -/
theorem hopfLinkCharacterOver_injective_of_isModular :
    Function.Injective (hopfLinkCharacterOver k r) := by
  intro a b h
  apply _root_.ModularData.injective_div_of_isUnit_det
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sMatrix_over k r hm))
    (ribbonSimpleDimensionOver_ne_zero k r)
  funext i
  simpa only [hopfLinkCharacter_simple_over, ribbonTrace_id_eq_ribbonSimpleDimensionOver]
    using DFunLike.congr_fun h (GrothendieckRing.of i.rep)

/-- R565. The normalized formula over the ground field for either
choice of the square root of the global dimension. -/
theorem categorical_verlinde_normalized_over {δ : k} (hδ : δ ^ 2 = D) (i j m : L) :
    (N i.rep j.rep m.rep : k) =
      ∑ a : L, S i a / δ * (S j a / δ) * (S (fusionDualClass k m) a / δ) / (S u a / δ) := by
  let := AdmitsFusion.ofExisting k C
  have h := (TensorCategory.verlinde_formula_proved r.θ hm δ
    (hδ.trans (premodularDim_eq_sum_over k r).symm)).2.2.2.2.2 i j m
  rw [SimpleClass.dual_eq_fusionDualClass] at h
  simpa only [fusionUnitClass, SimpleClass.unit] using h

/-- Pairing a row with the dimension vector selects the vacuum. -/
theorem sMatrix_dimension_sum_over (a : L) :
    ∑ j : L, S a j * d j = if a = u then D else 0 := by
  split
  · subst a
    simp only [sMatrix_vacuum_over, sq]
  rename_i ne
  by_contra h
  apply ne
  refine eq_of_rows_on_line (isUnit_sMatrix_over k r hm) (a := d a) (b := 1) (v := d)
    (fun i => ?_) (fun i => by rw [one_mul, sMatrix_vacuum_over])
  apply mul_right_cancel₀ h
  calc
    _ = ∑ j : L, (S a i * S a j) * d j := by simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ l : L, (S a l * d a) * ∑ j : L, (N i.rep j.rep l.rep : k) * d j := by
      simp_rw [sMatrix_product_over k r a i, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have dim := dual_fusion_dimension_sum_over k r i l
      simp only [ribbonTrace_id_eq_ribbonSimpleDimensionOver] at dim
      rw [dim]
      ring

/-- EGNO 8.14.2. The square of the unnormalized S-matrix acts by duality
times the global dimension. -/
theorem sMatrix_square_over (i j : L) :
    (S * S) i j = if i = fusionDualClass k j then D else 0 := by
  calc
    _ = ∑ l : L, (N i.rep j.rep l.rep : k) * ∑ a : L, S l a * d a := by
      simp only [Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [r.sMatrix_comm k i a, sMatrix_product_over]
      exact Finset.sum_congr rfl fun l _ => by rw [r.sMatrix_comm k a l, mul_assoc]
    _ = _ := by
      simp_rw [sMatrix_dimension_sum_over k r hm]
      have e := congrArg (fun z : ℤ => (z : k)) (fusionMultiplicity_unit k i j)
      simp only [Int.cast_natCast, apply_ite Int.cast, Int.cast_one, Int.cast_zero] at e
      simp [mul_ite, e, ite_mul]

/-- A modular category has nonzero global dimension, in any characteristic. -/
theorem ribbonGlobalDimension_ne_zero_over : D ≠ 0 := by
  let : Nonempty L := ⟨u⟩
  intro h
  have hz : S * S = 0 := by
    ext i j
    simp [sMatrix_square_over k r hm, h]
  exact ((isUnit_sMatrix_over k r hm).mul (isUnit_sMatrix_over k r hm)).ne_zero hz

/-- Orthogonality of a row against one with the second label dualized. -/
theorem sMatrix_orthogonality_over (i j : L) :
    ∑ a : L, S i a * S (fusionDualClass k j) a = if i = j then D else 0 := by
  simpa only [Matrix.mul_apply, r.sMatrix_comm k (fusionDualClass k j),
    fusionDualClass_involutive k j] using sMatrix_square_over k r hm i (fusionDualClass k j)

/-- Dualizing either end of a Hopf link gives the same entry. This follows
from the commutation of `S` with its square. -/
theorem sMatrix_move_dual_over (i j : L) :
    S (fusionDualClass k i) j = S i (fusionDualClass k j) := by
  have h := congrArg (fun A : Matrix L L k => A i j) (Matrix.mul_assoc S S S)
  change ((S * S) * S) i j = (S * (S * S)) i j at h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h
  have flip (a : L) : i = fusionDualClass k a ↔ fusionDualClass k i = a := by
    constructor
    · rintro rfl
      exact fusionDualClass_involutive k a
    · rintro rfl
      exact (fusionDualClass_involutive k i).symm
  simp only [sMatrix_square_over k r hm, flip, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  exact mul_left_cancel₀ (ribbonGlobalDimension_ne_zero_over k r hm)
    (h.trans (mul_comm _ _))

/-- EGNO 8.14.4. Verlinde's formula for the tensor multiplicities of three
simples. The dual appears on the output label. -/
theorem categorical_verlinde_over (i j m : L) :
    D * (N i.rep j.rep m.rep : k) =
      ∑ a : L, S a i * S a j * S a (fusionDualClass k m) / d a := by
  let n (l : L) := (N i.rep j.rep l.rep : k)
  have row (a : L) : S a i * S a j * S a (fusionDualClass k m) / d a =
      ∑ l : L, n l * (S l a * S (fusionDualClass k m) a) := by
    rw [sMatrix_product_over, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [r.sMatrix_comm k l a, r.sMatrix_comm k (fusionDualClass k m) a]
    have nz := ribbonSimpleDimensionOver_ne_zero k r a
    dsimp only [n]
    field_simp
  simp_rw [row]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sMatrix_orthogonality_over k r hm]
  simp [n, mul_comm]

/-- EGNO 8.14.6. The formal codegree is a sum of products of integral character
values, with duality replacing the complex conjugate. -/
theorem ribbonCodegree_isIntegral_over (i : L) : IsIntegral ℤ (D / d i ^ 2) := by
  have h := sMatrix_orthogonality_over k r hm i i
  simp only [↓reduceIte] at h
  rw [← h, Finset.sum_div]
  refine IsIntegral.sum _ fun a _ => ?_
  have hi := (hopfLinkRatio_isIntegral_over k r i a).mul
    (hopfLinkRatio_isIntegral_over k r (fusionDualClass k i) a)
  rwa [div_mul_div_comm, ribbonSimpleDimension_dual_over, ← sq] at hi

/-- The modular case of EGNO 9.3.5. -/
theorem modularDimension_div_simple_over (i : L) : IsIntegral ℤ (D / d i) := by
  have hi : IsIntegral ℤ (d i) := pivotalDimension_isIntegral k _ _
  have nz := ribbonSimpleDimensionOver_ne_zero k r i
  rw [show D / d i = D / d i ^ 2 * d i by field_simp]
  exact (ribbonCodegree_isIntegral_over k r hm i).mul hi

/-- EGNO 8.20.16 for modular ribbon categories, with the denominator in the
authors’ correction. No characteristic assumption is needed. -/
theorem normalized_sMatrix_orthogonality_over (i j : L) :
    ∑ a : L, (d a) ^ 2 * (S a i / (d a * d i)) *
      (S (fusionDualClass k a) j / (d (fusionDualClass k a) * d j)) =
        if i = j then D / (d i) ^ 2 else 0 := by
  calc
    _ = (∑ a : L, S i a * S (fusionDualClass k j) a) / (d i * d j) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ribbonSimpleDimension_dual_over, sMatrix_move_dual_over k r hm,
        r.sMatrix_comm k i a, r.sMatrix_comm k (fusionDualClass k j) a]
      have ha := ribbonSimpleDimensionOver_ne_zero k r a
      have hi := ribbonSimpleDimensionOver_ne_zero k r i
      have hj := ribbonSimpleDimensionOver_ne_zero k r j
      field_simp
    _ = _ := by
      rw [sMatrix_orthogonality_over k r hm]
      by_cases h : i = j <;> simp [h, sq]

end CatLib.FusionCenter
