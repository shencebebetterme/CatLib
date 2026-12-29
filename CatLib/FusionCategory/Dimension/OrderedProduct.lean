/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:17:31 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Commuting
public import CatLib.FusionRing.BasedRingTrace

/-! # The dimension of an ordered product of fusion subcategories

For Gelaki's Lemma 3.2 one must allow noncommuting factors. Let the first
regular element act on the left and the second on the right. Their product
is a symmetric nonnegative matrix, idempotent up to scale. Its unit column
agrees with that of the ordered product acting on the left.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Matrix Finset
open scoped Classical
namespace CatLib.ClosedSimpleClasses
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "Sub" => ClosedSimpleClasses k C
local notation "u₀" => fusionUnitClass (C := C) k
local notation "d" => (fun i : I => fusionFPDim k (SimpleClass.rep i))
local notation "δ" => fusionDualClass (C := C) k
local notation "M" => realFusionMatrix (C := C) k

private theorem rotate (i j l : I) : M i l j = M (δ l) (δ j) i := by
  let B := fusionBasedRingData (C := C) k
  have e := B.coeff_rotate i j l
  change (fusionClassBasis k).repr (fusionClassBasis k i * fusionClassBasis k j) l =
    (fusionClassBasis k).repr (fusionClassBasis k (δ l) * fusionClassBasis k i) (δ j) at e
  rw [fusionClassBasis_mul_coeff, fusionClassBasis_mul_coeff] at e
  change (fusionMultiplicity k i.rep j.rep l.rep : ℝ) =
    (fusionMultiplicity k (δ l).rep i.rep (δ j).rep : ℝ)
  exact_mod_cast e

/-- Right multiplication by the regular element, transported by duality. -/
def rightRegularMatrix (S : Sub) : Matrix I I ℝ :=
  let e := (fusionDualClass_involutive (C := C) k).toPerm
  (S.regularMatrix k).submatrix e e

theorem rightRegularMatrix_apply (S : Sub) (i j : I) :
    S.rightRegularMatrix i j = (M j * S.regularMatrix k) i u₀ := by
  change S.regularMatrix k (δ i) (δ j) = _
  conv_lhs => rw [← S.regularMatrix_symmetric, transpose_apply]
  rw [Matrix.mul_apply]
  simp only [S.regularMatrix_unitColumn]
  rw [regularMatrix, Matrix.sum_apply, sum_filter]
  apply sum_congr rfl
  intro b _
  rw [rotate j b i, rotate (δ i) j (δ b), fusionDualClass_involutive]
  split <;> simp [mul_comm]

theorem rightRegularMatrix_unit (S : Sub) (i : I) :
    S.rightRegularMatrix i u₀ = S.regularMatrix k i u₀ := by
  let B := fusionBasedRingData (C := C) k
  have unit : δ u₀ = u₀ := by
    change B.dual u₀ = u₀
    have e : B.basis u₀ = 1 := fusionClassBasis_unit k
    apply B.basis.injective
    rw [← B.anti_basis, e, map_one, MulOpposite.unop_one]
  change S.regularMatrix k (δ i) (δ u₀) = _
  have mem : S.mem (δ i) ↔ S.mem i :=
    ⟨fun h => (fusionDualClass_involutive k i) ▸ S.dual _ h, S.dual i⟩
  rw [unit, S.regularMatrix_unitColumn, S.regularMatrix_unitColumn, mem, fpDim_dualClass]

theorem rightRegularMatrix_mulVec (S : Sub) :
    S.rightRegularMatrix *ᵥ d = S.fpDim • d := by
  let e := (fusionDualClass_involutive (C := C) k).toPerm
  have eq : d ∘ e.symm = d := funext (fpDim_dualClass k)
  change (S.regularMatrix k).submatrix e e *ᵥ d = _
  rw [submatrix_mulVec_equiv, eq, S.regularMatrix_mulVec]
  funext i
  exact congrArg (S.fpDim * ·) (fpDim_dualClass k i)

theorem rightRegularMatrix_square (S : Sub) :
    S.rightRegularMatrix * S.rightRegularMatrix = S.fpDim • S.rightRegularMatrix := by
  unfold rightRegularMatrix
  rw [submatrix_mul_equiv, S.regularMatrix_square]
  rfl

theorem regularMatrix_comm_right (S T : Sub) :
    Commute (S.regularMatrix k) T.rightRegularMatrix := by
  have left (a : I) : Commute (M a) T.rightRegularMatrix := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [T.rightRegularMatrix_apply]
    calc
      _ = (M a * (M j * T.regularMatrix k)) i u₀ := rfl
      _ = _ := by
        rw [← Matrix.mul_assoc, realFusionMatrix_mul, Finset.sum_mul, Matrix.sum_apply]
        simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_comm]
  show S.regularMatrix k * T.rightRegularMatrix = T.rightRegularMatrix * S.regularMatrix k
  rw [regularMatrix, Finset.sum_mul, Finset.mul_sum]
  exact sum_congr rfl fun a _ => by rw [Matrix.smul_mul, Matrix.mul_smul, (left a).eq]

/-- The sum of squares on the simples of the ordered product. -/
def productFPDim (S T : Sub) : ℝ :=
  ∑ i ∈ univ.filter (S.productSupport T), d i ^ 2

/-- Gelaki, Lemma 3.2. Neither braiding nor commutation is needed. -/
theorem productFPDim_mul_inf (S T : Sub) :
    S.productFPDim T * (S ⊓ T).fpDim = S.fpDim * T.fpDim := by
  let A := S.regularMatrix k
  let B := T.rightRegularMatrix
  let r := S.fpDim * T.fpDim
  have nn (i j : I) : 0 ≤ (A*B) i j :=
    sum_nonneg fun l _ => mul_nonneg (S.regularMatrix_nonneg ..) (T.regularMatrix_nonneg ..)
  have comm : Commute A B := S.regularMatrix_comm_right T
  have symB : Bᵀ = B := by
    ext i j
    exact congrFun (congrFun T.regularMatrix_symmetric (δ i)) (δ j)
  have sym : (A*B)ᵀ = A*B := by rw [transpose_mul, S.regularMatrix_symmetric, symB, comm.eq]
  have square : (A*B)*(A*B) = r • (A*B) := by
    calc
      _ = (A*A)*(B*B) := by rw [mul_assoc, ← mul_assoc B, ← comm.eq]; simp [mul_assoc]
      _ = _ := by rw [S.regularMatrix_square, T.rightRegularMatrix_square,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have eig : (A*B) *ᵥ d = r • d := by
    rw [← mulVec_mulVec, T.rightRegularMatrix_mulVec, mulVec_smul,
      S.regularMatrix_mulVec, smul_smul, mul_comm T.fpDim]
  have col (i : I) : (A*B) i u₀ = (S.regularMatrix k * T.regularMatrix k) i u₀ := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact sum_congr rfl fun b _ => congrArg (A i b * ·) (T.rightRegularMatrix_unit b)
  have diag := (col u₀).trans (S.regularProduct_diagonal T)
  have mass := PositiveMatrix.diagonal_mul_mass (A*B) d r nn sym square (mul_pos S.fpDim_pos T.fpDim_pos)
    (fusionFPDim_rep_pos k) eig u₀ (diag.symm ▸ (S ⊓ T).fpDim_pos)
  have support : univ.filter (fun i => 0 < (A*B) i u₀) = univ.filter (S.productSupport T) :=
    Finset.ext fun i => by rw [mem_filter, mem_filter, col, regularProduct_pos_iff_productSupport]
  have unit : fusionFPDim k (fusionUnitClass (C := C) k).rep = 1 :=
    (fusionFPDim_iso k (fusionUnitClassRepIso k)).trans (fusionFPDim_unit k)
  rw [support, diag, unit, one_pow, mul_one] at mass
  exact (mul_comm _ _).trans mass

/-- Gelaki, Definition 3.1. Every simple occurs in the ordered product. -/
def Factors (S T : Sub) : Prop := ∀ i : I, S.productSupport T i

omit [IsAlgClosed k] [Fintype I] in
/-- A covering ordered product generates the ambient category. -/
theorem Factors.sup_eq_top {S T : Sub} (h : S.Factors T) : S ⊔ T = ⊤ := by
  refine top_unique (fun i _ => ?_)
  obtain ⟨a,b,ha,hb,v⟩ := h i
  exact (S ⊔ T).mul a b i ((show S ≤ S ⊔ T from le_sup_left) ha)
    ((show T ≤ S ⊔ T from le_sup_right) hb) v.ne'

/-- Gelaki, Definition 3.4. The common simple labels consist of the unit. -/
def ExactFactorization (S T : Sub) : Prop :=
  S.Factors T ∧ ∀ i : I, S.mem i → T.mem i → i = u₀

omit [IsAlgClosed k] in
theorem productFPDim_le (S T : Sub) : S.productFPDim T ≤ fusionGlobalFPDim (C := C) k := by
  rw [fusionGlobalFPDim_numbering k (Equiv.refl I)]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

omit [IsAlgClosed k] in
theorem factors_iff_productFPDim (S T : Sub) :
    S.Factors T ↔ S.productFPDim T = fusionGlobalFPDim (C := C) k := by
  rw [fusionGlobalFPDim_numbering k (Equiv.refl I)]
  change S.Factors T ↔ (∑ i ∈ univ.filter (S.productSupport T), d i ^ 2) = ∑ i : I, d i ^ 2
  constructor
  · intro h
    rw [filter_true_of_mem (fun i _ => h i)]
  · intro eq i
    by_contra miss
    apply eq.not_lt
    exact sum_lt_sum_of_subset (filter_subset _ _) (i := i) (mem_univ _)
      (by simp [miss]) (sq_pos_of_pos (fusionFPDim_rep_pos k i)) (fun _ _ _ => sq_nonneg _)

/-- Gelaki, Corollary 3.3. -/
theorem factorization_bound (S T : Sub) :
    S.fpDim * T.fpDim / (S ⊓ T).fpDim ≤ fusionGlobalFPDim (C := C) k := by
  rw [← S.productFPDim_mul_inf T, mul_div_cancel_right₀ _ (S ⊓ T).fpDim_pos.ne']
  exact S.productFPDim_le T

theorem factors_iff_dim (S T : Sub) :
    S.Factors T ↔ S.fpDim * T.fpDim / (S ⊓ T).fpDim = fusionGlobalFPDim (C := C) k := by
  rw [← S.productFPDim_mul_inf T, mul_div_cancel_right₀ _ (S ⊓ T).fpDim_pos.ne']
  exact S.factors_iff_productFPDim T

theorem Factors.symm {S T : Sub} (h : S.Factors T) : T.Factors S := by
  rw [factors_iff_dim, inf_comm, mul_comm]
  exact (S.factors_iff_dim T).mp h

theorem ExactFactorization.symm {S T : Sub} (h : S.ExactFactorization T) :
    T.ExactFactorization S := ⟨h.1.symm, fun i ht hs => h.2 i hs ht⟩

end CatLib.ClosedSimpleClasses
