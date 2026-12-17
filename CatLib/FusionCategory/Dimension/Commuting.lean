/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:49:03 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.RegularMatrix
public import CatLib.FusionCategory.CommutingJoin
public import CatLib.LinearAlgebra.PositiveProjector

/-! # FP dimensions of joins and intersections

The product of the two regular matrices is symmetric and is idempotent up to
scale. Its tensor-unit column has support the join and diagonal entry the
dimension of the intersection. This gives EGNO, Lemma 8.21.6.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory Matrix Finset
open scoped Classical
namespace CatLib.ClosedSimpleClasses
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "Sub" => ClosedSimpleClasses k C
local notation "u₀" => fusionUnitClass (C := C) k
local notation "d" => (fun i : I => fusionFPDim k (SimpleClass.rep i))

/-- Simple factors suffice to detect all constituents of a join. -/
theorem mem_sup_iff_simple_product_of_commute (S T : Sub) (h : S.CommutesOnSimples T) (i : I) : (S ⊔ T).mem i ↔
    ∃ a b : I, S.mem a ∧ T.mem b ∧ 0 < fusionMultiplicity k a.rep b.rep i.rep := by
  constructor
  · intro hi
    obtain ⟨A,B,ha,hb,⟨p⟩⟩ := (mem_sup_iff_product_of_commute S T h i).mp hi
    have nz : p.i ≠ 0 := fun h => id_nonzero i.rep (by simpa [h] using p.retract.symm)
    have m := (Module.finrank_pos_iff_exists_ne_zero (R := k)).mpr ⟨p.i,nz⟩
    change 0 < Module.finrank k (i.rep ⟶ (tensorLeft A).obj B) at m
    rw [hom_finrank_map_eq_sum_simples] at m
    obtain ⟨b,_,pb⟩ := (sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp m
    have m' := Nat.pos_of_mul_pos_left pb
    change 0 < Module.finrank k (i.rep ⟶ (tensorRight b.rep).obj A) at m'
    rw [hom_finrank_map_eq_sum_simples] at m'
    obtain ⟨a,_,pa⟩ := (sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp m'
    exact ⟨a,b,ha _ (Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_mul_pos_right pa)),
      hb _ (Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_mul_pos_right pb)), Nat.pos_of_mul_pos_left pa⟩
  · rintro ⟨a,b,ha,hb,n⟩
    exact (S ⊔ T).mul a b i ((le_sup_left : S ≤ S ⊔ T) ha) ((le_sup_right : T ≤ S ⊔ T) hb) n.ne'

theorem fpDim_pos (S : Sub) : 0 < S.fpDim := by
  rw [S.fpDim_eq_sum]
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨u₀, mem_filter.mpr ⟨mem_univ _, S.unit⟩, sq_pos_of_pos (fusionFPDim_rep_pos k _)⟩

private theorem regularProduct_column (S T : Sub) (i : I) :
    (S.regularMatrix k * T.regularMatrix k) i u₀ =
    ∑ b ∈ univ.filter T.mem, ∑ a ∈ univ.filter S.mem,
      d a * realFusionMatrix k a i b * d b := by
  classical
  rw [Matrix.mul_apply, sum_filter]
  apply sum_congr rfl
  intro b _
  rw [T.regularMatrix_unitColumn]
  by_cases h : T.mem b
  · simp only [h, ite_true, regularMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum_mul]
  · simp [h]

/-- Support of the ordered product of two fusion subcategories. -/
def productSupport (S T : Sub) (i : I) : Prop :=
  ∃ a b : I, S.mem a ∧ T.mem b ∧ 0 < fusionMultiplicity k a.rep b.rep i.rep

theorem regularProduct_pos_iff_productSupport (S T : Sub) (i : I) :
    0 < (S.regularMatrix k * T.regularMatrix k) i u₀ ↔ S.productSupport T i := by
  rw [regularProduct_column]
  have nn (a b : I) : 0 ≤ d a * realFusionMatrix k a i b * d b :=
    mul_nonneg (mul_nonneg (fusionFPDim_rep_pos k a).le (Nat.cast_nonneg _)) (fusionFPDim_rep_pos k b).le
  rw [sum_pos_iff_of_nonneg (fun b _ => sum_nonneg fun a _ => nn a b)]
  simp_rw [sum_pos_iff_of_nonneg (fun a _ => nn a _)]
  constructor
  · rintro ⟨b,hb,a,ha,h⟩
    have pos := pos_of_mul_pos_right (pos_of_mul_pos_left h (fusionFPDim_rep_pos k b).le) (fusionFPDim_rep_pos k a).le
    change 0 < (fusionMultiplicity k a.rep b.rep i.rep : ℝ) at pos
    exact ⟨a,b,(mem_filter.mp ha).2,(mem_filter.mp hb).2, Nat.cast_pos.mp pos⟩
  · rintro ⟨a,b,ha,hb,h⟩
    have pos : 0 < realFusionMatrix k a i b := Nat.cast_pos.mpr h
    exact ⟨b,mem_filter.mpr ⟨mem_univ _,hb⟩,a,mem_filter.mpr ⟨mem_univ _,ha⟩,
      mul_pos (mul_pos (fusionFPDim_rep_pos k a) pos) (fusionFPDim_rep_pos k b)⟩

/-- The unit column of the product of regular elements detects the generated join. -/
theorem regularProduct_column_pos_iff_of_commute (S T : Sub) (h : S.CommutesOnSimples T) (i : I) :
    0 < (S.regularMatrix k * T.regularMatrix k) i u₀ ↔ (S ⊔ T).mem i := by
  rw [regularProduct_pos_iff_productSupport, mem_sup_iff_simple_product_of_commute _ _ h]
  rfl

theorem regularProduct_diagonal (S T : Sub) :
    (S.regularMatrix k * T.regularMatrix k) u₀ u₀ = (S ⊓ T).fpDim := by
  rw [Matrix.mul_apply, fpDim_eq_sum, sum_filter]
  apply sum_congr rfl
  intro j _
  rw [← show S.regularMatrix k j u₀ = S.regularMatrix k u₀ j from congrFun (congrFun S.regularMatrix_symmetric u₀) j,
    S.regularMatrix_unitColumn, T.regularMatrix_unitColumn]
  rw [show (S ⊓ T).mem j ↔ S.mem j ∧ T.mem j from Iff.rfl]
  by_cases hs : S.mem j <;> by_cases ht : T.mem j <;> simp [hs,ht,sq]

/-- EGNO 8.21.6. The product of the FP dimensions of two commuting fusion subcategories is the
product of the dimensions of their join and intersection. -/
theorem fpDim_mul_eq_sup_mul_inf_of_commute (S T : Sub) (h : S.CommutesOnSimples T) :
    S.fpDim * T.fpDim = (S ⊔ T).fpDim * (S ⊓ T).fpDim := by
  classical
  let A := S.regularMatrix k
  let B := T.regularMatrix k
  let r := S.fpDim * T.fpDim
  have nn (i j : I) : 0 ≤ (A*B) i j := sum_nonneg fun l _ => mul_nonneg (S.regularMatrix_nonneg ..) (T.regularMatrix_nonneg ..)
  have comm : Commute A B := S.regularMatrix_comm_of_simpleIso T h
  have sym : (A*B)ᵀ = A*B := by rw [transpose_mul, S.regularMatrix_symmetric, T.regularMatrix_symmetric, comm.eq]
  have square : (A*B)*(A*B) = r • (A*B) := by
    calc
      _ = (A*A)*(B*B) := by rw [mul_assoc, ← mul_assoc B, ← comm.eq]; simp [mul_assoc]
      _ = _ := by rw [S.regularMatrix_square, T.regularMatrix_square, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have eig : (A*B) *ᵥ d = r • d := by rw [← mulVec_mulVec, T.regularMatrix_mulVec, mulVec_smul,
    S.regularMatrix_mulVec, smul_smul, mul_comm T.fpDim]
  have diag := regularProduct_diagonal S T
  have mass := PositiveMatrix.diagonal_mul_mass (A*B) d r nn sym square (mul_pos S.fpDim_pos T.fpDim_pos)
    (fusionFPDim_rep_pos k) eig u₀ (diag.symm ▸ (S ⊓ T).fpDim_pos)
  have support : univ.filter (fun j => 0 < (A*B) j u₀) = univ.filter (S ⊔ T).mem :=
    Finset.ext fun i => by simp only [mem_filter, mem_univ, true_and, regularProduct_column_pos_iff_of_commute _ _ h, A, B]
  have unit : fusionFPDim k (fusionUnitClass (C := C) k).rep = 1 := (fusionFPDim_iso k (fusionUnitClassRepIso k)).trans (fusionFPDim_unit k)
  rw [support, diag, ← fpDim_eq_sum, unit, one_pow, mul_one] at mass
  exact mass.symm.trans (mul_comm ..)

end CatLib.ClosedSimpleClasses
