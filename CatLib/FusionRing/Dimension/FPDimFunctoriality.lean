/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionRing.Dimension.FusionFPDimension

/-! # Positive homomorphisms and the regular element (EGNO 3.3.13) -/

@[expose] public section
noncomputable section
open Matrix Finset
open scoped Classical
namespace CatLib.PositiveBasis
variable {ι A κ E : Type*} [Ring A] [Fintype ι] [Ring E] [Fintype κ]
  (B : PositiveBasis ι A) (C : PositiveBasis κ E)

theorem fpDim_eq_sum_coordinates (a : A) :
    B.fpDim a = ∑ i, (B.basis.repr a i : ℝ) * B.fpDim (B.basis i) := by
  conv => lhs; rw [← B.basis.sum_repr a, map_sum]
  simp_rw [LinearMap.map_smul, zsmul_eq_mul]

/-- EGNO 3.3.13(1). Every unital ring homomorphism with nonnegative matrix
in the indicated bases preserves Frobenius–Perron dimensions. -/
theorem fpDim_map (ub : B.IsUnital) (tb : B.IsTransitive) (uc : C.IsUnital)
    (tc : C.IsTransitive) (f : A →+* E) (hf : ∀ i k, 0 ≤ C.basis.repr (f (B.basis i)) k)
    (a : A) : C.fpDim (f a) = B.fpDim a := by
  let ψ := Complex.ofRealHom.comp ((C.fpDimRingHom uc tc).comp f)
  apply Complex.ofReal_injective
  apply B.eq_fpDim_of_nonnegative ub tb ψ
  intro i
  refine ⟨_, ?_, rfl⟩
  change 0 ≤ C.fpDim (f (B.basis i))
  rw [C.fpDim_eq_sum_coordinates]
  exact sum_nonneg fun j _ => _root_.mul_nonneg (by exact_mod_cast hf i j) (C.fpDim_basis_pos uc tc j).le

/-- The real matrix which takes an element of the source algebra, in basis
coordinates, to the coordinates of its image. -/
def mapMatrix (f : A →+* E) : Matrix κ ι ℝ := fun k i => (C.basis.repr (f (B.basis i)) k : ℝ)

private abbrev leftMatrix (a : A) := (Algebra.leftMulMatrix B.basis a).map (Int.castRingHom ℝ)

private theorem regular_eigen {v : ι → ℝ} (hv : B.IsRegularElement v) (a : A) :
    B.leftMatrix a *ᵥ v = B.fpDim a • v := funext fun k => by
  simpa [leftMatrix, mulVec, dotProduct, Algebra.leftMulMatrix_eq_repr_mul] using (hv.2 a k).1

private theorem intertwine (f : A →+* E) (a : A) :
    C.leftMatrix (f a) * B.mapMatrix C f = B.mapMatrix C f * B.leftMatrix a := by
  let F := f.toAddMonoidHom.toIntLinearMap
  have eq : (Algebra.lmul ℤ E (f a)).comp F = F.comp (Algebra.lmul ℤ A a) :=
    LinearMap.ext fun x => (f.map_mul a x).symm
  have z := congrArg (LinearMap.toMatrix B.basis C.basis) eq
  rw [LinearMap.toMatrix_comp B.basis C.basis C.basis,
    LinearMap.toMatrix_comp B.basis B.basis C.basis] at z
  have r := congrArg (fun M : Matrix κ ι ℤ => M.map (Int.castRingHom ℝ)) z
  have pm : (LinearMap.toMatrix B.basis C.basis F).map (Int.castRingHom ℝ) = B.mapMatrix C f := by
    ext k i
    simp [mapMatrix, LinearMap.toMatrix_apply, F]
  simpa only [leftMatrix, Algebra.leftMulMatrix_apply, Matrix.map_mul, pm] using r

private theorem leftMatrix_pos (h : B.IsTransitive) {a : A} (ha : ∀ i, 0 < B.basis.repr a i)
    (k j : ι) : 0 < B.leftMatrix a k j := by
  change 0 < ((Algebra.leftMulMatrix B.basis a k j : ℤ) : ℝ)
  norm_cast
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  change 0 < B.basis.coord k (a * B.basis j)
  rw [← B.basis.sum_repr a, sum_mul]
  simp only [smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
  obtain ⟨l, hl⟩ := (h j k).2
  exact sum_pos' (fun i _ => _root_.mul_nonneg (ha i).le (B.mul_nonneg i j k))
    ⟨l, mem_univ _, mul_pos (ha l) (lt_of_le_of_ne (B.mul_nonneg l j k) (Ne.symm hl))⟩

private theorem proportional_regular [Nonempty ι] (h : B.IsTransitive)
    (a : A) (ha : ∀ i, 0 < B.basis.repr a i) {w v : ι → ℝ}
    (pos : ∀ i, 0 < w i) (reg : B.IsRegularElement w)
    (he : B.leftMatrix a *ᵥ v = B.fpDim a • v) : ∃ c : ℝ, v = c • w := by
  obtain ⟨c, hc⟩ := PositiveMatrix.eigenvector_proportional (B.leftMatrix a)
    (B.leftMatrix_pos h ha) pos (B.regular_eigen reg a) he
  exact ⟨c, funext hc⟩

private theorem sum_basis_coordinate (j : ι) : B.basis.repr (∑ i, B.basis i) j = 1 := by
  change B.basis.coord j (∑ i, B.basis i) = 1
  simp [Module.Basis.coord_apply, Finsupp.single_apply]

private theorem regular_smul {v : ι → ℝ} (hv : B.IsRegularElement v) {c : ℝ} (hc : c ≠ 0) :
    B.IsRegularElement (c • v) := by
  refine ⟨smul_ne_zero hc hv.1, fun a j => ?_⟩
  obtain ⟨l, r⟩ := hv.2 a j
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← mul_sum, l, r, and_self]

/-- EGNO 3.3.13(2). If every target basis index occurs in an image, the
induced real linear map sends every regular element to a regular element. -/
theorem map_regular (ub : B.IsUnital) (tb : B.IsTransitive) (uc : C.IsUnital) (tc : C.IsTransitive)
    (f : A →+* E) (hf : ∀ i k, 0 ≤ C.basis.repr (f (B.basis i)) k)
    (cover : ∀ k, ∃ i, C.basis.repr (f (B.basis i)) k ≠ 0)
    {v : ι → ℝ} (hv : B.IsRegularElement v) : C.IsRegularElement (B.mapMatrix C f *ᵥ v) := by
  obtain ⟨w, wp, wr, _⟩ := B.exists_unique_complex_regular ub tb
  obtain ⟨u, up, ur, _⟩ := C.exists_unique_complex_regular uc tc
  let : Nonempty ι := ⟨ub.choose⟩
  let : Nonempty κ := ⟨uc.choose⟩
  let a := ∑ i, B.basis i
  let P := B.mapMatrix C f
  have ap (i : ι) : 0 < B.basis.repr a i := by rw [B.sum_basis_coordinate]; decide
  have fp (k : κ) : 0 < C.basis.repr (f a) k := by
    change 0 < C.basis.coord k (f (∑ i, B.basis i))
    rw [map_sum, map_sum]
    obtain ⟨i, hi⟩ := cover k
    exact sum_pos' (fun j _ => hf j k) ⟨i, mem_univ _, lt_of_le_of_ne (hf i k) (Ne.symm hi)⟩
  obtain ⟨c, eq⟩ := B.proportional_regular tb a ap wp wr (B.regular_eigen hv a)
  have cn : c ≠ 0 := fun hc => hv.1 (by simp [eq, hc])
  have ev : C.leftMatrix (f a) *ᵥ (P *ᵥ w) = C.fpDim (f a) • (P *ᵥ w) := by
    rw [mulVec_mulVec, B.intertwine C, ← mulVec_mulVec, B.regular_eigen wr, mulVec_smul,
      B.fpDim_map C ub tb uc tc f hf]
  obtain ⟨d, ed⟩ := C.proportional_regular tc (f a) fp up ur ev
  have pp (k : κ) : 0 < (P *ᵥ w) k := by
    obtain ⟨i, hi⟩ := cover k
    apply sum_pos' (fun j _ => _root_.mul_nonneg (by dsimp [P, mapMatrix]; exact_mod_cast hf j k : 0 ≤ P k j) (wp j).le)
    exact ⟨i, mem_univ _, mul_pos (by dsimp [P, mapMatrix]; exact_mod_cast lt_of_le_of_ne (hf i k) (Ne.symm hi) : 0 < P k i) (wp i)⟩
  have dn : d ≠ 0 := fun hd => (pp uc.choose).ne' (by simp [ed, hd])
  change C.IsRegularElement (P *ᵥ v)
  rw [eq, mulVec_smul, ed]
  exact C.regular_smul (C.regular_smul ur dn) cn

/-- EGNO 3.3.13(3). For a dominant positive unital homomorphism of fusion
rings, the scale on the canonical regular elements is the quotient of the two
global dimensions. This quotient is an algebraic integer. -/
theorem map_canonical_regular (B : BasedRingData ι A) (C : BasedRingData κ E)
    (ub : B.IsUnital) (uc : C.IsUnital) (f : A →+* E)
    (hf : ∀ i k, 0 ≤ C.basis.repr (f (B.basis i)) k)
    (cover : ∀ k, ∃ i, C.basis.repr (f (B.basis i)) k ≠ 0) :
    let q := B.globalFPDim / C.globalFPDim
    (B.mapMatrix C.toPositiveBasis f *ᵥ (fun i => B.fpDim (B.basis i)) =
      q • (fun k => C.fpDim (C.basis k))) ∧ _root_.IsIntegral ℤ q := by
  let tb := B.isTransitive_of_unital ub
  let tc := C.isTransitive_of_unital uc
  let d (i : ι) := B.fpDim (B.basis i)
  let e (k : κ) := C.fpDim (C.basis k)
  let P := B.mapMatrix C.toPositiveBasis f
  have pr := B.map_regular C.toPositiveBasis ub tb uc tc f hf cover (B.fpDim_isRegularElement ub)
  let : Nonempty κ := ⟨uc.choose⟩
  have ep (k : κ) : 0 < e k := C.fpDim_basis_pos uc tc k
  let s := ∑ k, C.basis k
  have sp (k : κ) : 0 < C.basis.repr s k := by rw [C.sum_basis_coordinate]; decide
  obtain ⟨c, eq⟩ := C.proportional_regular tc s sp ep (C.fpDim_isRegularElement uc)
    (C.regular_eigen pr s)
  change P *ᵥ d = c • e at eq
  have weight (i : ι) : ∑ k, P k i * e k = d i :=
    (C.fpDim_eq_sum_coordinates _).symm.trans (B.fpDim_map C.toPositiveBasis ub tb uc tc f hf _)
  have total : B.globalFPDim = c * C.globalFPDim := calc
    B.globalFPDim = ∑ i, (∑ k, P k i * e k) * d i := by
      simp only [weight, PositiveBasis.globalFPDim, sq, d]
    _ = ∑ k, (P *ᵥ d) k * e k := by
      simp only [Matrix.mulVec, dotProduct, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intros
      ring
    _ = c * C.globalFPDim := by
      rw [eq, PositiveBasis.globalFPDim, mul_sum]
      apply sum_congr rfl
      intro k _
      change c * e k * e k = c * e k ^ 2
      ring
  have gp : 0 < C.globalFPDim := sum_pos (fun k _ => sq_pos_of_pos (ep k)) univ_nonempty
  have ratio : B.globalFPDim / C.globalFPDim = c := (div_eq_iff gp.ne').mpr total
  dsimp only
  rw [ratio]
  refine ⟨eq, ?_⟩
  obtain ⟨u, hu⟩ := uc
  have eu : e u = 1 := by
    change C.fpDim (C.basis u) = 1
    rw [hu]
    exact (C.fpDimRingHom ⟨u, hu⟩ tc).map_one
  have value := congrFun eq u
  change (∑ i, P u i * d i) = c * e u at value
  rw [eu, mul_one] at value
  rw [← value]
  exact IsIntegral.sum _ fun i _ =>
    (isIntegral_intCast (R := ℤ) (B := ℝ) (C.basis.repr (f (B.basis i)) u)).mul (B.fpDim_integral ub tb _)

end CatLib.PositiveBasis
