/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:20:19 +08:00
-/
module

public import CatLib.FusionCategory.ModularExtension.Minimal.ChargeInvariant
public import CatLib.FusionCategory.ModularExtension.Minimal.Kinds
public import CatLib.FusionCategory.ModularHeight.IsingNumbering
public import CatLib.Modular.VerlindeOver

/-! # Realizing the eight positive Ising modular data

The braiding parameter is the positive twist of the spin line. We use the
matrix model of the corresponding Ising extension of super vector spaces.
The dimension row and orthogonality determine the S-matrix without choosing
a gauge for the three-spin associator.
-/

@[expose] public section
noncomputable section
namespace CatLib.Ising
open CategoryTheory MonoidalCategory FusionCenter ModularHeight TensorCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

/-- The normalized positive spin twists, equivalently the odd sixteenth roots. -/
abbrev Charge := {z : ℂ // z ^ 8 = -1}

namespace Charge

theorem card : Nat.card Charge = 8 := MinimalExtension.card_kinds.1

variable (z : Charge)

theorem primitive : IsPrimitiveRoot (z : ℂ) 16 := by
  rw [IsPrimitiveRoot.iff_orderOf]
  refine orderOf_eq_prime_pow (n := 3) (p := 2) ?_ ?_
  · change (z : ℂ) ^ 8 ≠ 1
    rw [z.property]
    norm_num
  · change (z : ℂ) ^ (8 * 2) = 1
    rw [pow_mul,z.property,neg_one_sq]

/-- The matrix category defined by the Ising F- and R-symbols, with its fermion. -/
def extension : MinimalExtension (SVec ℂ) :=
  (Sixteen.Model.extension (Sixteen.isingExtensionData z.property)).toMinimal

theorem standard : Sixteen.IsIsingType z z.extension.ι :=
  Sixteen.Model.isStandard (Sixteen.isingExtensionData z.property)

/-- Forget the fermion marking, keeping the linear braided category. -/
abbrev model : Witt.Model ℂ := z.extension.X

theorem globalDim : fusionGlobalFPDim (C := z.model.C) ℂ = 4 := by
  have h := (SuperWitt.isMinimalExtension_iff (B := SuperWitt.sVec ℂ)
    (U := z.model) z.extension.i).mp z.extension.minimal
  rw [← h]
  change 2 * fusionGlobalFPDim (C := SVec ℂ) ℂ = 4
  rw [SVec.globalFPDim]
  norm_num

/-- The unique positive ribbon on the Ising model at charge `z`. -/
@[instance_reducible] def ribbon : RibbonStructure z.model.C :=
  (Mext.exists_positiveRibbon z.extension.isMinimalExtension).choose

theorem positive : PositiveRibbon z.ribbon :=
  (Mext.exists_positiveRibbon z.extension.isMinimalExtension).choose_spec.1

theorem modular : z.ribbon.IsModular ℂ :=
  (Mext.exists_positiveRibbon z.extension.isMinimalExtension).choose_spec.2

theorem charge [Fintype (SimpleClass z.model.C)] : multiplicativeCentralCharge z.ribbon = z :=
  z.extension.isMinimalExtension.isInvariant_unique
    (z.extension.isMinimalExtension.isInvariant_charge z.positive)
    (Sixteen.IsIsingType.isInvariant z.property z.standard)

/-- The simple classes in the order vacuum, fermion, spin. -/
def numbering : IsingNumbering z.model z.ribbon z := by
  let := SimpleClass.fintype ℂ z.model.C
  exact (isingNumbering_of_primitive (X := z.model) z.positive z.charge z.primitive z.globalDim).some

end Charge

section Matrix
variable {X : Witt.Model ℂ} {r : RibbonStructure X.C} {θ : ℂ}
    (n : IsingNumbering X r θ) (p : PositiveRibbon r)

theorem numbered_dimension (i : Label) : fusionFPDim ℂ (n.e i).rep =
    ![1, 1, Real.sqrt 2] i := by
  fin_cases i
  · change fusionFPDim ℂ (n.e 0).rep = 1
    rw [n.unit, fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ), fusionFPDim_unit]
  · exact fusionFPDim_rep_of_invertible ℂ _ n.fermion.invertible
  · change fusionFPDim ℂ (n.e 2).rep = Real.sqrt 2
    rw [← n.spin_sq, Real.sqrt_sq (fusionFPDim_rep_pos ℂ _).le]

include p in
theorem numbered_ribbonDimension (a : Label) :
    ribbonSimpleDimensionOver ℂ r (n.e a) = dimension a := by
  rw [← ribbonTrace_id_eq_ribbonSimpleDimensionOver, p.dimension, numbered_dimension n]
  fin_cases a <;> simp [dimension_spin, show dimension 0 = 1 by rfl, show dimension 1 = 1 by rfl]

include p in
/-- Orthogonality with the positive vacuum row fixes the mixed and spin entries. -/
theorem numbered_sMatrix (i j : Label) : r.sMatrix ℂ (n.e i) (n.e j) = S i j := by
  let := SimpleClass.fintype ℂ X.C
  have hm := r.isModular_iff_isMugerNondegenerate.mpr X.nd
  let A := fun i j => r.sMatrix ℂ (n.e i) (n.e j)
  have dim := numbered_ribbonDimension n p
  have row (a : Label) : A 0 a = dimension a := by
    rw [show A 0 a = _ from congrArg (fun x => r.sMatrix ℂ x (n.e a)) n.unit,
      sMatrix_vacuum_over, dim]
  have symm (a b : Label) : A a b = A b a := r.sMatrix_comm ℂ _ _
  have col (a : Label) : A a 0 = dimension a := (symm _ _).trans (row a)
  have ff : A 1 1 = 1 := by
    have h : Centralizes (n.e 1).rep (n.e 1).rep := by
      change (β_ _ _).hom ≫ (β_ _ _).hom = _
      simp [n.fermion.crossing]
    unfold A
    rw [r.sMatrix_of_centralizes ℂ _ _ h, ← ribbonTrace_id_eq_pivotalDimension,
      ribbonTrace_id_eq_ribbonSimpleDimensionOver, dim]
    exact one_mul _
  have orth (a : Label) (ha : a ≠ 0) :
      A a 0 + A a 1 + A a 2 * dimension 2 = 0 := by
    have e := sMatrix_dimension_sum_over ℂ r hm (n.e a)
    rw [ite_eq_right (by rw [← n.unit]; exact n.e.injective.ne ha), ← n.e.sum_comp, Fin.sum_univ_three] at e
    simpa only [dim, show dimension 0 = 1 by rfl, show dimension 1 = 1 by rfl, mul_one] using e
  have fs : A 1 2 = -dimension 2 := by
    have h := orth 1 (by decide)
    rw [col,ff,show dimension 1 = 1 by rfl,dimension_spin] at h
    rw [dimension_spin]
    apply mul_right_cancel₀ Sixteen.ofReal_sqrt_two_ne_zero
    rw [neg_mul, ← sq, Sixteen.ofReal_sqrt_two_sq]
    linear_combination h
  have sf := (symm 2 1).trans fs
  have ss : A 2 2 = 0 := by
    have h := orth 2 (by decide)
    rw [col,sf,add_neg_cancel,zero_add,dimension_spin] at h
    exact (mul_eq_zero.mp h).resolve_right Sixteen.ofReal_sqrt_two_ne_zero
  change A i j = _
  fin_cases i <;> fin_cases j <;> first | exact row _ | exact col _ | exact ff | exact fs | exact sf | exact ss

end Matrix

/-- Every permitted positive Ising datum occurs on an actual modular category. -/
theorem exists_positive_data (θ : ℂ) (h : θ ^ 8 = -1) :
    ∃ (X : Witt.Model ℂ) (r : RibbonStructure X.C) (e : Label ≃ SimpleClass X.C),
      r.IsModular ℂ ∧ e 0 = fusionUnitClass ℂ ∧
      (∀ i j, r.sMatrix ℂ (e i) (e j) = S i j) ∧
      ∀ i, FusionCenter.twistScalar ℂ r (e i) = ![1, -1, θ] i :=
  let z : Charge := ⟨θ,h⟩
  ⟨z.model, z.ribbon, z.numbering.e, z.modular, z.numbering.unit,
    numbered_sMatrix z.numbering z.positive, z.numbering.twist⟩

end CatLib.Ising
