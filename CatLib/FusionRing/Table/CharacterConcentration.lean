module

public import CatLib.FusionRing.Dimension.CharacterConcentration
public import CatLib.FusionRing.CharacterMoments
public import CatLib.FusionRing.Table.CasimirSpectrum
public import CatLib.FusionRing.Dimension.FusionFPDimension

/-! # Determinant obstruction for a concentrated fusion-matrix column

The complete character table supplies the determinant and the mass of all
non-Perron eigenvalues. The test uses only the Perron dimension of the
label, the global Perron dimension, and the row codegrees.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable
open Matrix
open scoped Classical ComplexConjugate
variable {n : ℕ} {t : FusionTable n} {u : Fin n} {dual : Fin n → Fin n}

/-- Duality of the fusion table conjugates every one-dimensional character,
even when the table has non-self-dual labels. -/
theorem Laws.character_dual_conj (h : t.Laws u dual) (χ : h.regularAlgebra →+* ℂ) (i : Fin n) :
    χ (h.basis (dual i)) = conj (χ (h.basis i)) := by
  let d (j : Fin n) := χ (h.basis j)
  have unital : d u = 1 := by simp [d]
  have mult (j k : Fin n) : d j * d k = ∑ z, (t j k z : ℂ) * d z := by
    change χ _ * χ _ = _
    rw [← map_mul,h.basis_mul,map_sum]
    simp [d,zsmul_eq_mul]
  let s := ∑ j, d j * conj (d j)
  have pos : 0 < ∑ j, Complex.normSq (d j) :=
    Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨u,Finset.mem_univ _,by simp [unital]⟩
  have nz : s ≠ 0 := by
    dsimp only [s]
    simp_rw [Complex.mul_conj]
    exact_mod_cast pos.ne'
  change d (dual i) = conj (d i)
  apply mul_right_cancel₀ nz
  calc
    _ = ∑ j, (d (dual i) * d j) * conj (d j) := by simp [s,Finset.mul_sum,mul_assoc]
    _ = ∑ j, ∑ k, (t i k j : ℂ) * d k * conj (d j) := by
      simp_rw [mult,Finset.sum_mul,← h.reciprocity i]
    _ = ∑ k, d k * conj (d i * d k) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [mult,map_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp [mul_comm,mul_left_comm]
    _ = _ := by simp [s,Finset.mul_sum,mul_left_comm]

/-- The determinant of the integral fusion matrix of a basis label is
the product of its values in any complete character table. -/
theorem Laws.regular_det_eq_prod_characters (h : t.Laws u dual)
    (χ : Fin n → h.regularAlgebra →+* ℂ) (distinct : Function.Injective χ) (i : Fin n) :
    ((t.regular i).det : ℂ) = ∏ a, χ a (h.basis i) := by
  have eq : LinearMap.toMatrix h.basis h.basis (Algebra.lmul ℤ h.regularAlgebra (h.basis i)) = t.regular i := by
    ext a b
    rw [LinearMap.toMatrix_apply]
    exact h.basis_mul_coeff i b a
  rw [← eq, LinearMap.det_toMatrix]
  exact det_lmul_eq_prod_characters h.basis χ distinct _

/-- Completeness of the character table identifies its Perron row. -/
theorem Laws.exists_perron_character_row (h : t.Laws u dual)
    (χ : Fin n → h.regularAlgebra →+* ℂ) (distinct : Function.Injective χ) :
    ∃ b, ∀ i, χ b (h.basis i) = (t.fpDim i : ℂ) := by
  let B := h.basedRingData
  have unital : B.IsUnital := ⟨u,h.basis_unit⟩
  let ρ := B.fpDimRingHom unital (B.isTransitive_of_unital unital)
  have dc : t.DimensionCharacter (fun i => ρ (h.basis i)) := by
    constructor
    · exact B.fpDim_basis_pos unital (B.isTransitive_of_unital unital)
    · intro i j
      rw [←map_mul,h.basis_mul,map_sum]
      simp [zsmul_eq_mul]
  obtain ⟨b,hb⟩ := characters_exhaustive h.basis χ distinct rfl (Complex.ofRealHom.comp ρ)
  exact ⟨b,fun i => (DFunLike.congr_fun hb (h.basis i)).trans (congrArg Complex.ofReal (dc.fpDim_eq i).symm)⟩

/-- A sufficiently concentrated Perron eigenvalue forces the determinant
of the actual integral fusion matrix to vanish. The product on the right is
over all reciprocal codegrees, including the unique Perron row. -/
theorem Laws.regular_det_zero_of_perron_concentration (h : t.Laws u dual)
    (rank : 2 ≤ n) (χ : Fin n ↪ (h.regularAlgebra →+* ℂ)) (i : Fin n)
    (small : t.fpDim i ^ 2 *
      ((1 - t.fpDim i ^ 2 / t.globalFPDim) / (n-1 : ℕ)) ^ (n-1) <
      t.globalFPDim * ∏ a, (∑ j, ‖χ a (h.basis j)‖ ^ 2)⁻¹) : (t.regular i).det = 0 := by
  obtain ⟨b,hb⟩ := h.exists_perron_character_row χ χ.injective
  let f (a : Fin n) := ∑ j, ‖χ a (h.basis j)‖^2
  have pos (a : Fin n) : 0 < f a :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨u,Finset.mem_univ _,by simp [h.basis_unit]⟩
  have db (j : Fin n) : ‖χ b (h.basis j)‖ = t.fpDim j := by
    rw [hb,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (t.fpDim_nonneg j)]
  have fb : f b = t.globalFPDim := by simp only [f,db,globalFPDim]
  let J := Finset.univ.erase b
  have card : Fintype.card J = n - 1 := by
    simp only [J,Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
  have : Nonempty J := Fintype.card_pos_iff.mp (by rw [card]; omega)
  let w (a : J) := (f a.val)⁻¹
  have spec : ((t.regular i).det : ℂ) = χ b (h.basis i) * ∏ a : J, χ a.val (h.basis i) := by
    rw [h.regular_det_eq_prod_characters χ χ.injective]
    calc
      _ = χ b (h.basis i) * ∏ a ∈ J, χ a (h.basis i) :=
        (Finset.mul_prod_erase _ (fun a => χ a (h.basis i)) (Finset.mem_univ b)).symm
      _ = _ := congrArg (χ b (h.basis i) * ·) (Finset.prod_subtype J (fun _ => Iff.rfl) _)
  have mass : ∑ a : J, w a * ‖χ a.val (h.basis i)‖^2 = 1 - t.fpDim i^2/t.globalFPDim := by
    have col := h.basedRingData.character_column_residual χ χ.injective
      (fun a j => h.character_dual_conj (χ a) j) u h.basis_unit i b
    change ∑ a ∈ J, ‖χ a (h.basis i)‖^2 / f a = 1 - ‖χ b (h.basis i)‖^2 / f b at col
    rw [Finset.sum_subtype J (fun _ => Iff.rfl)] at col
    simpa only [w,div_eq_inv_mul,db,fb] using col
  have prod : t.globalFPDim * (∏ a, (f a)⁻¹) = ∏ a : J, w a := by
    rw [← Finset.mul_prod_erase Finset.univ (fun a => (f a)⁻¹) (Finset.mem_univ b), ← mul_assoc,
      ← fb,mul_inv_cancel₀ (pos b).ne',one_mul]
    exact Finset.prod_subtype J (fun _ => Iff.rfl) _
  apply det_eq_zero_of_character_concentration (t.regular i) (χ b (h.basis i))
    (fun a : J => χ a.val (h.basis i)) w (fun a => inv_pos.mpr (pos a.val)) spec
  rw [db,mass,card,←prod]
  exact small

end CatLib.FusionTable
