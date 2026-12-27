/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.OperatorAlgebra.Subfactor.Tower.Vertical
public import CatLib.OperatorAlgebra.Subfactor.Tower.Extremal

@[expose] public section
namespace CatLib

namespace Subfactor

namespace Tower

universe u v

variable {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-! ### The horizontal expectations -/

/-- The conditional expectation onto `T k` preserves adjoints. -/
theorem cexp_star (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x : B} (hx : x ∈ T (k + 1)) :
    cexp T tr k (star x) = star (cexp T tr k x) :=
  cexp_eq h (star_mem hx) (star_mem (cexp_mem T tr k x)) fun z hz => by
    have h1 : star (cexp T tr k x) * z = star (star z * cexp T tr k x) := by
      rw [star_mul, star_star]
    have h2 : star x * z = star (star z * x) := by rw [star_mul, star_star]
    rw [h1, h2, h.tr_star (mul_mem (star_mem hz) (cexp_mem T tr k x)),
      h.tr_star (mul_mem (h.mono k (star_mem hz)) hx), tr_mul_cexp h hx (star_mem hz)]

/-! ### Dual bases of the form `a`, `star a` -/

/-- Dual bases `a`, `star a` of `T (i + 1)` over `T i` give dual bases of the same form of
`T (i + 2)` over `T (i + 1)`. -/
theorem IsBasisPairAt.exists_succ_star (h : IsAlgebraicJonesTower T e tr) {i n : ℕ}
    {a : Fin n → B} (hab : IsBasisPairAt T e i a fun k => star (a k)) :
    ∃ a' : Fin n → B, IsBasisPairAt T e (i + 1) a' fun k => star (a' k) := by
  obtain ⟨r, hr, hr'⟩ := h.exists_tau_pos
  have hcd : ((Real.sqrt r : ℝ) : ℂ)⁻¹ * ((Real.sqrt r : ℝ) : ℂ)⁻¹ * tr (e 1) = 1 := by
    rw [hr', ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hr.le,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne')]
  have h1 := hab.succ h hcd
  have h2 : (fun k => ((Real.sqrt r : ℝ) : ℂ)⁻¹ • (e (i + 1) * star (a k))) =
      fun k => star (((Real.sqrt r : ℝ) : ℂ)⁻¹ • (a k * e (i + 1))) := funext fun k => by
    rw [star_smul, star_mul, h.star_e i, Complex.star_def, map_inv₀, Complex.conj_ofReal]
  rw [h2] at h1
  exact ⟨_, h1⟩


variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- The Jones tower of a subfactor has, at every level `i`, dual bases of `T (i + 1)` over `T i`
of the form `a`, `star a`. -/
theorem exists_isBasisPairAt_star (hJ : IsJonesTower N M T e tr) (i : ℕ) :
    ∃ (n : ℕ) (a : Fin n → B), IsBasisPairAt T e i a fun k => star (a k) := by
  induction i with
  | zero =>
    obtain ⟨n, a, hab, -⟩ := exists_isBasisPair_star hJ
    exact ⟨n, a, hab⟩
  | succ i ih =>
    obtain ⟨n, a, hab⟩ := ih
    obtain ⟨a', hab'⟩ := hab.exists_succ_star hJ.isAlgebraic
    exact ⟨n, a', hab'⟩

end Tower

end Subfactor
