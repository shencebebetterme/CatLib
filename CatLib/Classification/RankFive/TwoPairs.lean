/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:47:17 +08:00
-/
module

public import CatLib.Classification.RankFive.NormalizeDescent
public import CatLib.Classification.RankFive.PairBounds
import CatLib.NumberTheory.QuadraticEmbeddings

/-! # Quadratic descent with a second pair

We use the signed matrix in the setting of S. Palcoux, *Grothendieck
rings of complex fusion categories: rank 5*, §6.2. Here the fixed row
is rational after determinant normalization. Paired products give integral
norms. This reduces the obstruction to an inequality in real variables,
with no estimate of the conductor.
-/

@[expose] public section
namespace CatLib.RankFive.DescentMatrix
open QuadraticCharacter
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
variable (m : DescentMatrix) [FiniteDimensional ℚ m.K]
    (deg : Module.finrank ℚ m.K = 2) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (move : m.π σ = Equiv.swap 0 1 * Equiv.swap 2 3)

local notation "p" => ((Equiv.swap (0 : Fin 5) 1 * Equiv.swap 2 3) : Equiv.Perm (Fin 5))

omit [FiniteDimensional ℚ m.K] in
private theorem first_mem : (m.x 0 : ℂ) ∈ m.K := by
  rw [m.field_eq]
  exact IntermediateField.mem_adjoin_simple_self ℚ _

include deg move

omit [FiniteDimensional ℚ m.K] in
private theorem embedding (z : m.K) :
    ((Algebra.trace ℚ m.K z : ℚ) : ℂ) = (z:ℂ) + σ.toRingEquiv z ∧
    ((Algebra.norm ℚ z : ℚ) : ℂ) = (z:ℂ) * σ.toRingEquiv z := by
  apply quadratic_embedding_pair_of_move m.K deg m.first_mem _ z
  change σ (m.x 0 : ℂ) ≠ (m.x 0 : ℂ)
  rw [m.xaction, move, show p 0 = 1 by decide +kernel]
  exact mt Complex.ofReal_inj.mp (m.xmin 1 (by decide)).ne'

private theorem inv (i j : Fin 5) : σ (σ (m.T i j)) = m.T i j :=
  (trace_conjugate (m.embedding deg σ move) (m.T_mem i j)).2

private theorem signs (i : Fin 5) : m.ε σ i * m.ε σ (m.π σ i) = 1 := by
  have e : σ (m.ε σ i) = m.ε σ i := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ ((m.ε_sq σ i).trans (one_pow 2).symm) with h|h <;>
      simp [h]
  have h := m.inv deg σ move i 0
  rw [m.T_action, map_mul, e, m.T_action, ← mul_assoc,
    show m.π σ (m.π σ i) = i by rw [move]; exact (show ∀ i, p (p i) = i by decide +kernel) i] at h
  exact mul_right_cancel₀ (m.T_ne i) (h.trans (one_mul _).symm)

private theorem fixed_sign : m.ε σ 4 = 1 := by
  have a := m.signs deg σ move 0
  have b := m.signs deg σ move 2
  rw [move, show p 0 = 1 by decide +kernel] at a
  rw [move, show p 2 = 3 by decide +kernel] at b
  have s := m.prod_ε σ
  rw [move, show Equiv.Perm.sign p = 1 by decide +kernel, Fin.prod_univ_five, a,
    one_mul, b, one_mul] at s
  simpa using s

private theorem fixed (i : Fin 5) : σ (m.T i 4) = m.T i 4 := by
  rw [m.T_symm, m.T_action, m.fixed_sign deg σ move, move,
    show p 4 = 4 by decide +kernel, one_mul]

private theorem fixed_coordinate (i : Fin 5) :
    ∃ n : ℤ, m.T i 4 = (n:ℂ) * m.T 4 0 := by
  have h : σ (m.T 4 i / m.T 4 0) = m.T 4 i / m.T 4 0 := by
    rw [m.T_symm 4 i, m.T_symm 4 0,map_div₀,m.fixed deg σ move,m.fixed deg σ move]
  obtain ⟨n,e⟩ := quadratic_fixed_integer (m.embedding deg σ move)
    (m.K.div_mem (m.T_mem 4 i) (m.T_mem 4 0)) (m.T_integral 4 i) h
  exact ⟨n, (m.T_symm i 4).trans ((div_eq_iff (m.T_ne 4)).mp e.symm)⟩

private theorem fixed_norm (i : Fin 5) :
    ∃ n : ℤ, (n:ℂ)*(m.T i 0*σ (m.T i 0)) = m.T i 4 ^ 2 := by
  obtain ⟨_,b,_,e⟩ := quadratic_trace_norm_integers m.K (m.embedding deg σ move)
    (m.K.div_mem (m.T_mem i 4) (m.T_mem i 0)) (m.T_integral i 4)
  change (b:ℂ) = m.T i 4 / m.T i 0 * σ (m.T i 4 / m.T i 0) at e
  rw [map_div₀, m.fixed deg σ move,div_mul_div_comm, ← sq] at e
  exact ⟨b,((div_eq_iff (mul_ne_zero (m.T_ne i) ((map_ne_zero σ).mpr (m.T_ne i)))).mp e.symm).symm⟩

private theorem fourth_inverse :
    ∃ n : ℤ, 0 < n ∧ (n:ℂ)^2 * m.T 4 0 ^ 2 = 1 := by
  have h : IsIntegral ℤ (m.T 4 0)⁻¹ := by
    apply IsIntegral.of_pow (by decide : 0 < 2)
    have e : (m.T 4 0)⁻¹ ^ 2 = ∑ j, (m.T 4 j / m.T 4 0) ^ 2 := by
      simp only [div_pow, ← Finset.sum_div]
      simp only [pow_two]
      rw [m.T_dot 4 4, ite_eq_left rfl, one_div, mul_inv_rev]
    rw [e]
    exact IsIntegral.sum _ fun i _ => (m.T_integral 4 i).pow 2
  obtain ⟨n,hn⟩ := quadratic_fixed_integer (m.embedding deg σ move)
    (m.K.inv_mem (m.T_mem 4 0)) h (by
      change σ (m.T 4 0)⁻¹ = _
      rw [map_inv₀, m.T_symm 4 0,m.fixed deg σ move])
  have nn : n ≠ 0 := by
    rintro rfl
    exact inv_ne_zero (m.T_ne 4) (hn.symm.trans (Int.cast_zero))
  refine ⟨|n|, abs_pos.mpr nn, ?_⟩
  rw [← Int.cast_pow, sq_abs,Int.cast_pow,hn,← mul_pow, inv_mul_cancel₀ (m.T_ne 4),one_pow]

omit [FiniteDimensional ℚ m.K] deg move in
private theorem conjugate (i : Fin 5) :
    ∃ v : ℝ, (v:ℂ) = σ (m.T i 0) ∧ v^2 = m.q (m.π σ i) := by
  have e : ((σ (m.T i 0)).re : ℂ) = σ (m.T i 0) := by
    rw [m.T_action]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ ((m.ε_sq σ i).trans (one_pow 2).symm) with h|h <;>
      simp [h, m.T_real]
  refine ⟨_,e, Complex.ofReal_injective ?_⟩
  rw [Complex.ofReal_pow,e,← map_pow,m.T_weight,m.qaction]

private theorem paired_square (i : Fin 5) :
    m.T (m.π σ i) 4 ^ 2 = m.T i 4 ^ 2 := by
  have h := m.fixed deg σ move i
  rw [m.T_action] at h
  rw [← h, mul_pow, m.ε_sq, one_mul]

private theorem paired_dot (i : Fin 5) :
    m.T (m.π σ i) 0 * m.T (m.π σ i) 4 = σ (m.T i 0) * m.T i 4 := by
  have h := m.fixed deg σ move i
  rw [m.T_action] at h
  rw [← h, m.T_action, mul_mul_mul_comm, ← sq, m.ε_sq, one_mul]

private theorem paired_product (i : Fin 5) :
    m.T (m.π σ i) 0 * σ (m.T (m.π σ i) 0) = m.T i 0 * σ (m.T i 0) := by
  rw [m.T_action σ (m.π σ i), m.T_action σ i, show m.π σ (m.π σ i) = i by
    rw [move]; exact (show ∀ i, p (p i) = i by decide +kernel) i]
  have e : m.ε σ (m.π σ i) = m.ε σ i := by
    have h : m.ε σ i ≠ 0 := fun hz => by have := m.ε_sq σ i; simp [hz] at this
    apply mul_left_cancel₀ h
    rw [m.signs deg σ move, ← sq, m.ε_sq]
  rw [e]
  ring

private theorem paired_ortho :
    2 * (m.T 0 0 * σ (m.T 0 0)) + 2 * (m.T 2 0 * σ (m.T 2 0)) + m.T 4 0 ^ 2 = 0 := by
  have e : ∑ i, m.T i 0 * σ (m.T i 0) = 0 := by
    have h := m.T_dot 0 1
    have d : (0:Fin 5) ≠ 1 := by decide
    simp only [d, ↓reduceIte] at h
    calc
      _ = m.ε σ 0 * ∑ i, m.T 0 i * m.T 1 i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [m.T_symm i 0, m.T_action, move, show p 0 = 1 by decide +kernel]
        ring
      _ = 0 := by rw [h, mul_zero]
  have h0 := m.paired_product deg σ move 0
  have h2 := m.paired_product deg σ move 2
  have h4 : σ (m.T 4 0) = m.T 4 0 := by rw [m.T_symm]; exact m.fixed deg σ move 0
  rw [move,show p 0 = 1 by decide +kernel] at h0
  rw [move,show p 2 = 3 by decide +kernel] at h2
  rw [Fin.sum_univ_five,h0,h2,h4] at e
  linear_combination e

private theorem fourth_length {n a b : ℤ} (hn : (n:ℂ)^2 * m.T 4 0 ^ 2 = 1)
    (ha : m.T 2 4 = a * m.T 4 0) (hb : m.T 4 4 = b * m.T 4 0) :
    n^2 = 2 + 2*a^2 + b^2 := by
  have e : ∑ i, m.T i 4 ^ 2 = 1 := by
    rw [show (∑ i, m.T i 4 ^ 2) = ∑ i, m.T 4 i * m.T 4 i from
      Finset.sum_congr rfl (fun i _ => by rw [m.T_symm, sq]),m.T_dot,ite_eq_left rfl]
  have h0 := m.paired_square deg σ move 0
  have h2 := m.paired_square deg σ move 2
  rw [move,show p 0 = 1 by decide +kernel] at h0
  rw [move,show p 2 = 3 by decide +kernel] at h2
  rw [Fin.sum_univ_five,h0,h2,ha,hb,m.T_symm 0 4] at e
  have q : (n:ℂ)^2 = 2 + 2*(a:ℂ)^2 + (b:ℂ)^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (m.T_ne 4))
    linear_combination hn - e
  exact_mod_cast q

private theorem fourth_dot {a b : ℤ} (ha : m.T 2 4 = a * m.T 4 0)
    (hb : m.T 4 4 = b * m.T 4 0) :
    m.T 0 0 + σ (m.T 0 0) + a * (m.T 2 0 + σ (m.T 2 0)) + b*m.T 4 0 = 0 := by
  have e : ∑ i, m.T i 0 * m.T i 4 = 0 := by
    rw [show (∑ i, m.T i 0 * m.T i 4) = ∑ i, m.T 0 i * m.T 4 i from
      Finset.sum_congr rfl (fun i _ => by rw [m.T_symm i 0,m.T_symm i 4]),m.T_dot,
      ite_eq_right (by decide)]
  have h0 := m.paired_dot deg σ move 0
  have h2 := m.paired_dot deg σ move 2
  rw [move,show p 0 = 1 by decide +kernel] at h0
  rw [move,show p 2 = 3 by decide +kernel] at h2
  rw [Fin.sum_univ_five,h0,h2,ha,hb,m.T_symm 0 4] at e
  apply mul_right_cancel₀ (m.T_ne 4)
  linear_combination e

private theorem ratio_int :
    ∃ t d : ℤ, (t:ℝ) = m.x 0 / m.q 0 + m.x 1 / m.q 1 ∧
      (d:ℝ) = m.x 0 / m.q 0 * (m.x 1 / m.q 1) := by
  have q : (m.q 0 : ℂ) ∈ m.K := by rw [← m.T_weight]; exact m.K.pow_mem (m.T_mem ..) 2
  obtain ⟨t,d,ht,hd⟩ := quadratic_trace_norm_integers m.K (m.embedding deg σ move)
    (m.K.div_mem m.first_mem q) (m.ratio 0)
  have e : σ.toRingEquiv ((m.x 0 : ℂ) / m.q 0) = (m.x 1 : ℂ) / m.q 1 := by
    change σ ((m.x 0 : ℂ) / m.q 0) = _
    rw [map_div₀, m.xaction, m.qaction, move, show p 0 = 1 by decide +kernel]
  rw [e] at ht hd
  exact ⟨t,d,Complex.ofReal_injective (by push_cast; exact ht),
    Complex.ofReal_injective (by push_cast; exact hd)⟩

/-- Quadratic signed data with two transposed pairs cannot give a
smaller dimension ratio at the unit. -/
theorem twoPairs_false (lt : m.x 0 / m.q 0 < 1)
    (mass : m.x 0 + m.x 1 ≤ 1 - m.q 4) : False := by
  have qr (i : Fin 5) : (m.T i 0).re^2 = m.q i := Complex.ofReal_injective (by
    rw [Complex.ofReal_pow,m.T_real,m.T_weight])
  obtain ⟨v,hv,qv⟩ := m.conjugate σ 0
  obtain ⟨x,hx,qx⟩ := m.conjugate σ 2
  rw [move, show p 0 = 1 by decide +kernel] at qv
  rw [move, show p 2 = 3 by decide +kernel] at qx
  obtain ⟨c,hc,yc⟩ := m.fourth_inverse deg σ move
  obtain ⟨a,ha⟩ := m.fixed_coordinate deg σ move 2
  obtain ⟨b,hb⟩ := m.fixed_coordinate deg σ move 4
  obtain ⟨n,hn⟩ := m.fixed_norm deg σ move 0
  obtain ⟨l,hl⟩ := m.fixed_norm deg σ move 2
  obtain ⟨t,d,ht,hd⟩ := m.ratio_int deg σ move
  refine two_pair_mass_impossible (u := (m.T 0 0).re) (v := v)
    (w := (m.T 2 0).re) (x := x) (y := (m.T 4 0).re) (n := n) (l := l)
    hc ?_ (m.fourth_length deg σ move yc ha hb) ?_ ?_ ?_ ?_ ?_ ?_
    (div_pos (m.xpos _) (m.qpos _)) (div_pos (m.xpos _) (m.qpos _)) lt ht hd ?_
  · apply Complex.ofReal_injective
    push_cast
    rwa [m.T_real]
  · rw [qr,qv,qr,qx,qr]
    exact (Fin.sum_univ_five m.q).symm.trans m.qsum
  · apply Complex.ofReal_injective
    push_cast
    simp only [hv,hx,m.T_real]
    exact m.paired_ortho deg σ move
  · apply Complex.ofReal_injective
    push_cast
    simp only [hv,hx,m.T_real]
    exact m.fourth_dot deg σ move ha hb
  · apply Complex.ofReal_injective
    push_cast
    rw [hv,m.T_real,m.T_real,hn,m.T_symm 0 4]
  · apply Complex.ofReal_injective
    push_cast
    rw [hx,m.T_real,m.T_real,hl,ha,mul_pow]
  · rw [qr,qv]
    simpa only [move,show p 0 = 1 by decide +kernel] using m.qmin σ
  · rw [qr,qv,qr, div_mul_cancel₀ _ (m.qpos 0).ne', div_mul_cancel₀ _ (m.qpos 1).ne']
    exact mass

end CatLib.RankFive.DescentMatrix
