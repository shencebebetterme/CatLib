/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.Models.SlTwo.FourPunctures

/-! # Four-puncture bracket action and the Andersen–Masbaum–Ueno theorem
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.FourPunctures
open ArtinBraid ArtinBraid.Burau Matrix

variable {k : Type*} [Field k]

/-- Value of a contractible circle in the bracket convention. -/
def loop (a : k) := -a^2 - a⁻¹^2

/-- Capping two neighbors and inserting a cup in the two-pairing basis. -/
def cap (a : k) (i : Fin 3) : Matrix (Fin 2) (Fin 2) k :=
  if i = 1 then !![0,0;1,loop a] else !![loop a,1;0,0]

/-- Every half-twist acts by the Kauffman resolution up to a single
common normalization. -/
theorem bracket_crossing (a : kˣ) (i : Fin 3) :
    (a:k) • (1 : Matrix (Fin 2) (Fin 2) k) + (a:k)⁻¹ • cap (a:k) i =
      (-(a:k)⁻¹^3) • matrix (a^2) 3 (fold (generator 4 i)) := by
  rw [fold_generator]
  split <;> rw [matrix_three] <;>
    ext j l <;> fin_cases j <;> fin_cases l <;>
    simp_all [cap,loop] <;> field_simp <;> ring

/-- Closing the two pairings against themselves makes two circles.
Crossing the choices makes one. -/
def gram (a : k) : Matrix (Fin 2) (Fin 2) k :=
  !![loop a ^ 2, loop a; loop a,loop a ^ 2]

theorem gram_det_ne_zero {p : ℕ} (hp : 7 ≤ p) {a : k} (ha : IsPrimitiveRoot a (2*p)) :
    (gram a).det ≠ 0 := by
  have hu := ha.ne_zero (by omega)
  have h₁ : loop a ≠ 0 := by
    intro h
    unfold loop at h
    field_simp at h
    apply ha.pow_ne_one_of_pos_of_lt (l := 8) (by decide) (by omega)
    linear_combination (1-a^4) * h
  have h₂ : loop a ^ 2 - 1 ≠ 0 := by
    intro h
    unfold loop at h
    field_simp at h
    apply ha.pow_ne_one_of_pos_of_lt (l := 12) (by decide) (by omega)
    linear_combination (a^4-1) * h
  rw [gram,det_fin_two_of]
  convert mul_ne_zero (pow_ne_zero 2 h₁) h₂ using 1
  ring

theorem radical_eq_bot {p : ℕ} (hp : 7 ≤ p) {a : k} (ha : IsPrimitiveRoot a (2*p)) :
    LinearMap.ker (Matrix.toLin' (gram a)) = ⊥ :=
  LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_of_det_ne_zero (gram_det_ne_zero hp ha))

/-- Andersen–Masbaum–Ueno in the four-puncture presentation at the
bracket parameter. For all large levels the raw pairing space is already
nondegenerate and no positive power acts trivially on its operators. -/
theorem amu {φ : MappingClass} (hφ : IsPseudoAnosov φ) :
    ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ a : ℂˣ, IsPrimitiveRoot (a : ℂ) (2*p) →
      LinearMap.ker (Matrix.toLin' (gram (a:ℂ))) = ⊥ ∧
      ∀ d : ℕ, 0 < d → quantum (a^2) φ ^ d ≠ 1 := by
  apply Filter.eventually_atTop.1
  filter_upwards [eventually_infinite_order hφ,Filter.eventually_ge_atTop 7] with p ho hp
  intro a ha
  refine ⟨radical_eq_bot hp ha,fun d hd eq => ho (a^2) ?_
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨d,hd,eq⟩)⟩
  rw [Units.val_pow_eq_pow_val]
  exact ha.pow (by omega) rfl

end CatLib.SlTwo.FourPunctures
