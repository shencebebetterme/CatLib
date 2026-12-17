/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 21:24:02 +08:00
-/
module

public import CatLib.NumberTheory.CarmichaelBound
public import CatLib.Modular.CategoricalVerlinde
public import CatLib.Modular.HigherGaussGalois
public import Mathlib.NumberTheory.Cyclotomic.Basic

/-! # Cyclotomic fields of normalized S-matrix columns

Gannon and Schopieray, arXiv:1912.12260, §2. The positive Hopf-link
matrix is symmetric. We write its columns as rows.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory IntermediateField
open scoped Classical
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)
local notation "L" => SimpleClass C
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "u" => fusionUnitClass (C := C) ℂ

/-- The number field Lᵢ of the character at i. -/
def columnField (i : L) : IntermediateField ℚ ℂ :=
  adjoin ℚ (Set.range fun j => S i j / d i)

theorem columnField_finite (i : L) : FiniteDimensional ℚ (columnField r i) := by
  apply IntermediateField.finiteDimensional_adjoin
  rintro _ ⟨j, rfl⟩
  exact (hopfLinkRatio_isIntegral r i j).tower_top

theorem columnField_abelian (i : L) : IsAbelianGalois ℚ (columnField r i) := by
  obtain ⟨n, ζ, pos, prim, mem⟩ := sMatrix_cyclotomic r
  have le : columnField r i ≤ ℚ⟮ζ⟯ := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨j, rfl⟩
    have h := mem u i
    rw [sMatrix_vacuum_over] at h
    exact ℚ⟮ζ⟯.div_mem (mem i j) h
  let : NeZero n := ⟨pos.ne'⟩
  let : IsCyclotomicExtension {n} ℚ ℚ⟮ζ⟯ := by
    change IsCyclotomicExtension {n} ℚ ℚ⟮ζ⟯.toSubalgebra
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic ((prim.isIntegral pos).tower_top (A := ℚ)).isAlgebraic]
    exact prim.adjoin_isCyclotomicExtension ℚ
  let := IsCyclotomicExtension.isAbelianGalois {n} ℚ ℚ⟮ζ⟯
  exact IsAbelianGalois.of_algHom (inclusion le)

/-- The exponent of Gal(Lᵢ/ℚ). -/
def columnExponent (i : L) : ℕ :=
  Monoid.exponent (columnField r i ≃ₐ[ℚ] columnField r i)

theorem columnExponent_pos (i : L) : 0 < columnExponent r i := by
  let := columnField_finite r i
  exact Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite

theorem columnExponent_fixes (i : L) (σ : ℂ ≃ₐ[ℚ] ℂ) (j : L) :
    (σ ^ columnExponent r i) (S i j / d i) = S i j / d i := by
  let K := columnField r i
  let := columnField_abelian r i
  let a : K := ⟨S i j / d i, subset_adjoin ℚ _ ⟨j, rfl⟩⟩
  let f := AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := ℂ) K
  have lift (τ : ℂ ≃ₐ[ℚ] ℂ) : (f τ a : ℂ) = τ a := AlgEquiv.restrictNormal_commutes τ K a
  change (σ ^ columnExponent r i) (a : ℂ) = a
  rw [← lift, map_pow, columnExponent, Monoid.pow_exponent_eq_one]
  rfl

include hm in
theorem column_fixed_label {i l : L} (h : ∀ j, S i j / d i = S l j / d l) : i = l := by
  apply hopfLinkCharacter_injective_of_isModular r hm
  apply RingHom.ext
  intro X
  rw [← (simpleBasis ℂ).sum_repr X]
  simp only [map_sum, map_zsmul, simpleBasis_apply, hopfLinkCharacter_simple,
    ribbonTrace_id_eq_ribbonSimpleDimension, h]

/-- Squared Galois symmetry for a choice of linear normalization. -/
def HasSquaredGaloisSymmetry (t : L → ℂ) : Prop :=
  ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ π : Equiv.Perm L,
    (∀ i j, σ (S i j / d i) = S (π i) j / d (π i)) ∧ ∀ i, σ (σ (t i)) = t (π i)

include hm in
/-- Proposition 2.1 for any diagonal satisfying squared Galois symmetry. -/
theorem column_order_bound {t : L → ℂ} (symm : HasSquaredGaloisSymmetry r t)
    (i : L) (fin : IsOfFinOrder (t i)) :
    orderOf (t i) ∣ carmichaelBound (2 * columnExponent r i) := by
  apply orderOf_dvd_carmichaelBound fin (Nat.mul_pos (by decide) (columnExponent_pos r i))
  intro σ
  obtain ⟨π, move, act⟩ := symm (σ ^ columnExponent r i)
  have e := column_fixed_label r hm (i := i) (l := π i)
    fun j => (columnExponent_fixes r i σ j).symm.trans (move i j)
  rw [two_mul, pow_add, AlgEquiv.mul_apply, act, ← e]

end CatLib.FusionCenter
