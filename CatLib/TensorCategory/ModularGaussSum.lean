/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.GaussSum.Laws
public import CatLib.TensorCategory.GlobalDimRibbon

@[expose] public section
open CatLib
/-! # The Gauss sums of a modular category: global dimension and quotient -/

open CategoryTheory MonoidalCategory

universe w v u

namespace CatLib.TensorCategory

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The global dimension of a modular category over an algebraically closed field is the product
of its two Gauss sums. -/
theorem IsModular.globalDim_eq_gaussSum_mul_gaussSum {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    globalDim k C = gaussSum k θ 1 * gaussSum k θ (-1) := by
  have := h.1.1
  rw [h.gaussSum_mul_gaussSum k]
  exact h.1.2.globalDim_eq_premodularDim k

/-- In a modular category over an algebraically closed field of characteristic zero the quotient
`τ⁺ / τ⁻` of the two Gauss sums is a root of unity. -/
theorem IsModular.isOfFinOrder_gaussSum_div_gaussSum [CharZero k] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsModular k θ) : IsOfFinOrder (gaussSum k θ 1 / gaussSum k θ (-1)) := by
  classical
  obtain ⟨hfin, -⟩ := h.2
  cases nonempty_fintype (SimpleClass C)
  have := h.1.1
  have : Nonempty (SimpleClass C) := ⟨SimpleClass.unit C k⟩
  have hn : 0 < Fintype.card (SimpleClass C) := Fintype.card_pos
  have hT : IsOfFinOrder (tMatrix k θ).det := h.1.isOfFinOrder_det_tMatrix k
  have hD : premodularDim k θ ≠ 0 := fun h0 => by
    have h4 := congrArg Matrix.det (h.sMatrix_pow_four k)
    rw [Matrix.det_pow, Matrix.det_smul, Matrix.det_one, mul_one, h0, zero_pow two_ne_zero,
      zero_pow hn.ne'] at h4
    exact (h.isUnit_det_sMatrix k).ne_zero (pow_eq_zero_iff (by norm_num) |>.mp h4)
  have e := h.gaussSum_neg_one_pow k
  rw [← h.gaussSum_mul_gaussSum k] at e hD
  set p := gaussSum k θ 1
  set m := gaussSum k θ (-1)
  set n := Fintype.card (SimpleClass C)
  have hp0 : p ≠ 0 := left_ne_zero_of_mul hD
  have hm0 : m ≠ 0 := right_ne_zero_of_mul hD
  have e4 : (p / m) ^ (2 * n) = ((tMatrix k θ).det ^ 12)⁻¹ := by
    have h5 : m ^ (2 * n) * m ^ (2 * n) =
        m ^ (2 * n) * (p ^ (2 * n) * (tMatrix k θ).det ^ 12) := by
      have h45 : m ^ (4 * n) = m ^ (2 * n) * m ^ (2 * n) := by
        rw [← pow_add]
        congr 1
        ring
      rw [← h45, e]
      ring
    rw [div_pow, mul_left_cancel₀ (pow_ne_zero (2 * n) hm0) h5, div_mul_eq_div_div,
      div_self (pow_ne_zero _ hp0), one_div]
  refine IsOfFinOrder.of_pow (n := 2 * n) ?_ (by omega)
  rw [e4]
  obtain ⟨N, hN, hx⟩ := isOfFinOrder_iff_pow_eq_one.mp hT
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨N, hN, by rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hx,
    one_pow, inv_one]⟩

end CatLib.TensorCategory
