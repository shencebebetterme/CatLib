/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 16:36:59 +08:00
-/
module

public import CatLib.Modular.HopfLink
public import CatLib.Modular.GaussSumTorsion
import CatLib.CategoryTheory.Abelian.SimpleComponents

/-! # Hopf links with one orientation reversed

Bakalov–Kirillov §3.1 uses a dualized row and the positive twist. We keep
the two conventions distinct. In particular the positive cubic relation
involves the positive Gauss sum, even for non-self-dual labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter

open CategoryTheory MonoidalCategory BraidedCategory Matrix
open scoped Classical

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)] (r : RibbonStructure C)

local notation "L" => SimpleClass C
local notation "d" => ribbonSimpleDimensionOver k r
local notation "t" => twistScalar k r
local notation "S" => r.sMatrix k
local notation "B" => hopfLinkMatrix k r
local notation "T" => diagonal (fun i : L => (t i)⁻¹)
local notation "U" => diagonal (twistScalar k r)
local notation "g" => positiveGaussSum k r
local notation "g₋" => negativeGaussSum k r
local notation "D" => ∑ a : L, d a ^ 2

omit [Fintype (SimpleClass C)] in
/-- Evaluate the closed second strand of a Hopf link, leaving a simple
first strand open. This partial trace needs no modularity. -/
theorem simple_encircling (i j : L) :
    pivotalPartialRight r.toBraidingTwist.toPivotal (doubleBraiding i.rep j.rep).hom =
      (S i j / d i) • 𝟙 i.rep := by
  obtain ⟨s, hs⟩ := endomorphism_simple_eq_smul_id k
    (pivotalPartialRight r.toBraidingTwist.toPivotal (doubleBraiding i.rep j.rep).hom)
  have e : S i j = s * d i := by
    rw [r.sMatrix_apply k i j]
    change hopfTraceOver k r i.rep j.rep = _
    rw [hopfTraceOver, ribbonTrace_partialRight_over, ← hs, map_smul]
    rw [smul_eq_mul, ribbonTrace_id_eq_ribbonSimpleDimensionOver]
  rw [e, mul_div_cancel_right₀ _ (ribbonSimpleDimensionOver_ne_zero k r i), hs]

omit [Fintype (SimpleClass C)] in
/-- The open strand may point down. In this orientation BK's matrix
appears without changing the label of the closing loop. -/
theorem hopfLink_encircling (i j : L) :
    pivotalPartialRight r.toBraidingTwist.toPivotal
      (doubleBraiding (fusionDualClass k i).rep j.rep).hom =
      (B i j / d i) • 𝟙 (fusionDualClass k i).rep := by
  rw [simple_encircling k r, ribbonSimpleDimension_dual_over]
  rfl

/-- Charge conjugation on the simple labels. -/
def dualLabelMatrix : Matrix L L k :=
  Matrix.of fun i j => if i = fusionDualClass k j then 1 else 0

local notation "E" => dualLabelMatrix (C := C) k

omit [BraidedCategory C] in
/-- Duality is an involution on simple labels. -/
theorem dualLabelMatrix_sq : E ^ 2 = 1 := by
  ext i j
  simp [dualLabelMatrix, sq, Matrix.mul_apply, Matrix.one_apply, mul_ite,
    fusionDualClass_involutive k j]

/-- The ribbon axiom makes the positive twist commute with conjugation. -/
theorem dualLabelMatrix_twist : E * U = U * E := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : i = fusionDualClass k j
  · subst i
    rw [ribbonTwist_dual_over, mul_comm]
  · simp [dualLabelMatrix, h]

variable (hm : r.IsModular k)
include hm

/-- BK's matrix is symmetric, despite the change in row labeling. -/
theorem hopfLinkMatrix_transpose : Bᵀ = B := by
  ext i j
  change S (fusionDualClass k j) i = S (fusionDualClass k i) j
  rw [sMatrix_move_dual_over k r hm j, r.sMatrix_comm k j]

/-- Reversing one of the two orientations gives the inverse up to the
global dimension. -/
theorem sMatrix_mul_hopfLink : S * B = D • (1 : Matrix L L k) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  change ∑ a : L, S i a * S (fusionDualClass k a) j = _
  simp only [sMatrix_move_dual_over k r hm _ j, ← Matrix.mul_apply,
    sMatrix_square_over k r hm, fusionDualClass_involutive k j, smul_eq_mul, mul_ite,
    mul_one, mul_zero]

/-- The other order of the orthogonality identity. -/
theorem hopfLink_mul_sMatrix : B * S = D • (1 : Matrix L L k) := by
  ext i j
  change (S * S) (fusionDualClass k i) j = _
  simp [sMatrix_square_over k r hm, Matrix.one_apply,
    (fusionDualClass_involutive (C := C) k).injective.eq_iff]

/-- Moving the reversed orientation through a middle label cancels it
with the second reversal. -/
theorem hopfLinkMatrix_sq : B ^ 2 = S ^ 2 := by
  ext i j
  rw [sq, sq, Matrix.mul_apply, Matrix.mul_apply]
  change ∑ a : L, S (fusionDualClass k i) a * S (fusionDualClass k a) j = _
  simp only [sMatrix_move_dual_over k r hm i]
  exact Equiv.sum_comp ((fusionDualClass_involutive (C := C) k).toPerm _)
    (fun a : L => S i a * S a j)

/-- BK (3.1.7). The square is charge conjugation times the product of
the two Gauss sums. -/
theorem hopfLinkMatrix_square_gauss : B ^ 2 = (g * g₋) • E := by
  rw [hopfLinkMatrix_sq k r hm, positive_mul_negativeGaussSum k r hm, sq]
  ext i j
  simp [sMatrix_square_over k r hm, dualLabelMatrix]

/-- Conjugation commutes with the oriented Hopf link. -/
theorem dualLabelMatrix_hopfLink : E * B = B * E := by
  have e := hopfLinkMatrix_square_gauss k r hm
  rw [positive_mul_negativeGaussSum k r hm] at e
  apply smul_right_injective _ (ribbonGlobalDimension_ne_zero_over k r hm)
  dsimp only
  rw [← smul_mul_assoc, ← mul_smul_comm, ← e, ← pow_succ', ← pow_succ]

/-- Reversing the two generators replaces the negative Gauss sum by the
positive one. We multiply by the old cubic relation before cancelling. -/
theorem hopfLink_twist_cube : (B * U) ^ 3 = g • B ^ 2 := by
  have tu : T * U = 1 := (ribbonTranslationGLOver k r).val_inv
  have ut : U * T = 1 := (ribbonTranslationGLOver k r).inv_val
  have xy : (S * T) * (U * B) = D • (1 : Matrix L L k) := by
    rw [← mul_assoc, mul_assoc S, tu, mul_one, sMatrix_mul_hopfLink k r hm]
  have yx : (U * B) * (S * T) = D • (1 : Matrix L L k) := by
    rw [← mul_assoc, mul_assoc U, hopfLink_mul_sMatrix k r hm, mul_smul_comm, mul_one,
      smul_mul_assoc, ut]
  have comm : Commute (S * T) (U * B) := xy.trans yx.symm
  have inv : (U * B) ^ 3 = g • B ^ 2 := by
    apply (((isUnit_sMatrix_over k r hm).mul (ribbonTranslationGLOver k r).isUnit).pow 3).mul_right_inj.mp
    change (S * T) ^ 3 * _ = (S * T) ^ 3 * _
    rw [← comm.mul_pow, xy, smul_pow, one_pow, sMatrix_mul_inverseTwist_cube_over k r hm,
      hopfLinkMatrix_sq k r hm, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_comm g₋, positive_mul_negativeGaussSum k r hm, ← pow_add,
      sMatrix_pow_four_over k r hm, smul_smul, pow_succ']
  simpa only [Matrix.transpose_pow, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.transpose_smul, hopfLinkMatrix_transpose k r hm] using congrArg Matrix.transpose inv

/-- Changing just the orientation in the inverse-twist relation inserts
one extra charge conjugation. -/
theorem hopfLink_inverseTwist_cube : (B * T) ^ 3 = g₋ • (B ^ 2 * E) := by
  have se : S * E = B := by
    ext i j
    change (S * E) i j = S (fusionDualClass k i) j
    simp [Matrix.mul_apply, dualLabelMatrix, mul_ite, sMatrix_move_dual_over k r hm i]
  have es : E * S = B := by
    have h := congrArg Matrix.transpose se
    have et : Eᵀ = E := by
      ext i j
      have e : j = fusionDualClass k i ↔ i = fusionDualClass k j := by
        constructor <;> rintro rfl <;> exact (fusionDualClass_involutive k _).symm
      simp only [dualLabelMatrix, transpose_apply, of_apply, e]
    have st : Sᵀ = S := by ext i j; exact r.sMatrix_comm k j i
    simpa only [transpose_mul, et, st, hopfLinkMatrix_transpose k r hm] using h
  have et : E * T = T * E := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : i = fusionDualClass k j
    · subst i
      rw [ribbonTwist_dual_over, mul_comm]
    · simp [dualLabelMatrix, h]
  have comm : Commute (S * T) E :=
    (show Commute S E from se.trans es.symm).mul_left (show Commute T E from et.symm)
  rw [show B * T = S * T * E by rw [mul_assoc S, ← et, ← mul_assoc, se],
    comm.mul_pow, sMatrix_mul_inverseTwist_cube_over k r hm, smul_mul_assoc,
    hopfLinkMatrix_sq k r hm, pow_succ E 2, dualLabelMatrix_sq, one_mul]

/-- Normalizing the two generators in the positive convention gives
the projective modular relations for either square root. -/
theorem normalized_hopfLink_relations {z : k} (hz : z ^ 2 = D) :
    (z⁻¹ • B) ^ 2 = E ∧ (z⁻¹ • B) ^ 4 = 1 ∧
      ((z⁻¹ • B) * U) ^ 3 = (g / z) • (z⁻¹ • B) ^ 2 := by
  have nz : z ≠ 0 := fun ez => ribbonGlobalDimension_ne_zero_over k r hm
    (hz.symm.trans (by simp [ez]))
  have e : (z⁻¹ • B) ^ 2 = E := by
    rw [smul_pow, hopfLinkMatrix_square_gauss k r hm, positive_mul_negativeGaussSum k r hm,
      smul_smul, ← hz, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 nz), one_smul]
  refine ⟨e, ?_, ?_⟩
  · rw [show 4 = 2 * 2 by decide, pow_mul, e, dualLabelMatrix_sq]
  · rw [smul_mul_assoc, smul_pow, hopfLink_twist_cube k r hm, smul_pow, smul_smul, smul_smul]
    congr 1
    ring

/-- BK 3.1.19. Every sixth root of the Gauss-sum ratio has finite order. -/
theorem anomaly_isOfFinOrder {ζ : k} (hζ : ζ ^ 6 = g / g₋) : IsOfFinOrder ζ := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (D) (show (0 : ℕ) < 2 by decide)
  have nz : g * g₋ ≠ 0 :=
    (positive_mul_negativeGaussSum k r hm).symm ▸ ribbonGlobalDimension_ne_zero_over k r hm
  have e : ζ ^ 6 = (g / z) ^ 2 := by
    rw [hζ, div_pow, hz, ← positive_mul_negativeGaussSum k r hm, sq,
      mul_div_mul_left _ _ (left_ne_zero_of_mul nz)]
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (normalizedGaussSum_isOfFinOrder k r hm hz)
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨6 * n, Nat.mul_pos (by decide) hn, by
    rw [pow_mul, e, ← pow_mul, Nat.mul_comm, pow_mul, h, one_pow]⟩

/-- Close a sum of colored loops around a strand, with a prescribed
weight on each color. The loop orientation here is parallel to the strand. -/
def weightedEncircling (w : L → k) (X : C) : X ⟶ X :=
  ∑ j : L, w j • pivotalPartialRight r.toBraidingTwist.toPivotal (doubleBraiding X j.rep).hom

omit hm in
/-- Schur's lemma turns a weighted closure into a matrix-vector product. -/
theorem weightedEncircling_simple (w : L → k) (i : L) :
    weightedEncircling k r w i.rep = ((∑ j : L, S i j * w j) / d i) • 𝟙 i.rep := by
  simp only [weightedEncircling, simple_encircling k r, smul_smul, Finset.sum_div,
    Finset.sum_smul, div_mul_eq_mul_div, mul_comm (w _)]

omit hm [IsAlgClosed k] in
/-- Sliding a morphism through an arbitrary linear combination of loops. -/
theorem weightedEncircling_naturality (w : L → k) {X Y : C} (f : X ⟶ Y) :
    f ≫ weightedEncircling k r w Y = weightedEncircling k r w X ≫ f := by
  simp only [weightedEncircling, Preadditive.comp_sum, Preadditive.sum_comp,
    Linear.comp_smul, Linear.smul_comp]
  exact Finset.sum_congr rfl fun j _ => congrArg (w j • ·)
    (pivotalPartialRight_naturality _ _ f _ _ (by simp [doubleBraiding]))

omit hm in
/-- The positive twisted Kirby color acts by the positive Gauss sum
times the inverse twist on a simple strand, even before modularity. -/
theorem positive_encircling (i : L) :
    weightedEncircling k r (fun j => t j * d j) i.rep =
      (g * (t i)⁻¹) • 𝟙 i.rep := by
  rw [weightedEncircling_simple]
  simp only [← mul_assoc, sMatrix_positiveGaussSum,
    mul_div_cancel_right₀ _ (ribbonSimpleDimensionOver_ne_zero k r i)]

omit hm in
/-- BK 3.1.6. On every object, in particular on a tensor product, the
positive twisted Kirby loop is the inverse twist times the Gauss sum. -/
theorem positive_encircling_obj (X : C) :
    weightedEncircling k r (fun j => t j * d j) X = g • r.θ.inv.app X := by
  apply hom_ext_from_simple k
  intro i a
  have inv : (t i)⁻¹ • 𝟙 i.rep = r.θ.inv.app i.rep := by
    apply (cancel_mono (r.θ.hom.app i.rep)).mp
    rw [Linear.smul_comp, Category.id_comp, r.θ.inv_hom_id_app, ← twistScalar_smul_id k r i,
      smul_smul, inv_mul_cancel₀ (show t i ≠ 0 from (Vafa.twistUnit k r i).ne_zero), one_smul]
    rfl
  rw [weightedEncircling_naturality, positive_encircling, ← smul_smul, inv,
    Linear.smul_comp, Linear.comp_smul]
  exact congrArg (g • ·) (r.θ.inv.naturality a).symm

/-- The negative twisted Kirby color acts by the negative Gauss sum
times the twist on a simple strand. -/
theorem negative_encircling (i : L) :
    weightedEncircling k r (fun j => (t j)⁻¹ * d j) i.rep = (g₋ * t i) • 𝟙 i.rep := by
  rw [weightedEncircling_simple]
  simp only [← mul_assoc, sMatrix_negativeGaussSum k r hm,
    mul_div_cancel_right₀ _ (ribbonSimpleDimensionOver_ne_zero k r i)]

/-- A dimension-weighted loop kills every non-vacuum simple strand. -/
theorem dimension_encircling (i : L) :
    weightedEncircling k r d i.rep =
      if i = fusionUnitClass k then D • 𝟙 i.rep else 0 := by
  rw [weightedEncircling_simple, sMatrix_dimension_sum_over k r hm]
  split
  · subst i
    rw [ribbonDimension_vacuum_over, div_one]
  · rw [zero_div, zero_smul]

open scoped MatrixGroups in
/-- BK 3.1.9. A compatible choice of square root and anomaly gives an
ordinary representation of the modular group, with the stated generators. -/
theorem exists_oriented_modular_representation {z ζ : k} (hz : z ^ 2 = D)
    (hζ : ζ ^ 3 = g / z) :
    ∃ ρ : SL(2, ℤ) →* GL L k,
      (ρ ModularGroup.S).val = z⁻¹ • B ∧ (ρ ModularGroup.T).val = ζ⁻¹ • U := by
  have nd := ribbonGlobalDimension_ne_zero_over k r hm
  have nz : z ≠ 0 := fun ez => nd (hz.symm.trans (by simp [ez]))
  have ng : g ≠ 0 := left_ne_zero_of_mul (show g * g₋ ≠ 0 by
    rw [positive_mul_negativeGaussSum k r hm]
    exact nd)
  have na : ζ ≠ 0 := fun e => div_ne_zero ng nz (hζ.symm.trans (by simp [e]))
  obtain ⟨_, four, cube⟩ := normalized_hopfLink_relations k r hm hz
  let a := z⁻¹ • B
  let s : GL L k := ⟨a, a ^ 3, by rw [← pow_succ']; exact four,
    by rw [← pow_succ]; exact four⟩
  let b : GL L k := ⟨ζ⁻¹ • U, ζ • T, by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ na, one_smul]
    exact (ribbonTranslationGLOver k r).inv_val, by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ na, one_smul]
    exact (ribbonTranslationGLOver k r).val_inv⟩
  have c : (s * b) ^ 3 = s ^ 2 := by
    apply Units.ext
    change ((z⁻¹ • B) * (ζ⁻¹ • U)) ^ 3 = (z⁻¹ • B) ^ 2
    rw [mul_smul_comm, smul_pow, cube, smul_smul, ← hζ, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 3 na), one_smul]
  obtain ⟨ρ, hs, ht⟩ := ModularGroupPresentation.exists_hom s b (Units.ext four) c
  exact ⟨ρ, by rw [hs], by rw [ht]⟩

end CatLib.FusionCenter
