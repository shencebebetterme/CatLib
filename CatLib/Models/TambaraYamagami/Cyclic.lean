/-
Adapted from PaperLib.CategoryTheory.Monoidal.TambaraYamagami (e40841e3).
Released under Apache 2.0. See licenses/PaperLib-LICENSE.
-/
module

public import CatLib.Models.TambaraYamagami.Pentagon
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Cyclic Tambara–Yamagami coefficients and both choices of sign -/

@[expose] public section

namespace CatLib.TambaraYamagami

open CatLib.Recoupling

section ZModSpecialization

/-- Canonical symmetric non-degenerate bicharacter on `ZMod N` (non-degenerate when `[NeZero N]`)
valued in `ℂˣ`, sending `(a, b)` to `exp(2πi * a.val * b.val / N)`. -/
noncomputable def cyclicBicharacter (N : ℕ) (a b : ZMod N) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * ((a.val * b.val : ℕ) : ℂ) / (N : ℂ)))
    (Complex.exp_ne_zero _)

@[simp, grind =] theorem coe_cyclicBicharacter (N : ℕ) (a b : ZMod N) :
    ((cyclicBicharacter N a b : ℂˣ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ((a.val * b.val : ℕ) : ℂ) / (N : ℂ)) := rfl

/-- `cyclicBicharacter N a b` agrees with `ZMod.stdAddChar (a * b)`. -/
theorem coe_cyclicBicharacter_eq_stdAddChar (N : ℕ) [NeZero N] (a b : ZMod N) :
    ((cyclicBicharacter N a b : ℂˣ) : ℂ) = ZMod.stdAddChar (a * b) := by
  have hab : (((a.val * b.val : ℕ) : ZMod N)) = a * b := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← hab, ZMod.stdAddChar_apply, ZMod.toCircle_natCast, coe_cyclicBicharacter]

/-- `cyclicBicharacter N` is a symmetric non-degenerate bicharacter for every
`N ≠ 0`. -/
instance instIsNondegenerateBicharacterZMod (N : ℕ) [NeZero N] :
    IsNondegenerateBicharacter (cyclicBicharacter N) where
  map_add_left a₁ a₂ b := Units.ext <| by
    simp only [Units.val_mul, coe_cyclicBicharacter_eq_stdAddChar, add_mul,
      AddChar.map_add_eq_mul]
  map_add_right a b₁ b₂ := Units.ext <| by
    simp only [Units.val_mul, coe_cyclicBicharacter_eq_stdAddChar, mul_add,
      AddChar.map_add_eq_mul]
  symm a b := Units.ext <| by
    simp only [coe_cyclicBicharacter_eq_stdAddChar, mul_comm]
  eq_zero_of_forall_eq_one a ha := by
    have h1 := congrArg (fun u : ℂˣ ↦ (u : ℂ)) (ha 1)
    rw [coe_cyclicBicharacter_eq_stdAddChar, mul_one, Units.val_one,
      ← (ZMod.stdAddChar (N := N)).map_zero_eq_one] at h1
    exact ZMod.injective_stdAddChar h1

/-- Sign-indexed duality scalar `τ = ε / √N ∈ ℂ` (`ε ∈ {1, -1}`) for `ZMod N`. -/
noncomputable def cyclicTau (N : ℕ) (ε : ℤˣ) : ℂ :=
  ((ε : ℤ) : ℂ) / (Real.sqrt N : ℂ)

@[simp, grind =] theorem cyclicTau_apply (N : ℕ) (ε : ℤˣ) :
    cyclicTau N ε = ((ε : ℤ) : ℂ) / (Real.sqrt N : ℂ) := rfl

/-- `(cyclicBicharacter N, cyclicTau N ε)` is a valid Tambara–Yamagami
pair for every `N ≠ 0` and sign `ε : ℤˣ`. -/
instance instIsParameterPairZMod (N : ℕ) [NeZero N] (ε : ℤˣ) :
    IsParameterPair (cyclicBicharacter N) (cyclicTau N ε) where
  card_mul_sq := by
    have hsqR : (Real.sqrt N : ℂ) ^ 2 = (N : ℂ) := by
      norm_cast; exact Real.sq_sqrt (Nat.cast_nonneg N)
    have hε : ((ε : ℤ) : ℂ) ^ 2 = 1 := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
    rw [ZMod.card, cyclicTau_apply, div_pow, hε, hsqR,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N))]

/-- Coherence of the cyclic `ZMod N` Tambara–Yamagami `F`-symbols over `ℂ` for both signs
`ε : ℤˣ`. -/
theorem cyclic_pentagon (N : ℕ) [NeZero N] (ε : ℤˣ) :
    SatisfiesPentagon fusion
      (fSymbol (cyclicBicharacter N)
        (cyclicTau N ε)) :=
  (pentagon_iff _ _ fun a ↦
    ⟨IsSymmetricBicharacter.map_zero_left a, IsSymmetricBicharacter.map_zero_right a⟩).mpr
      inferInstance

/-- Both choices of the duality scalar over `ZMod 2` satisfy the pentagon and are distinct. -/
theorem satisfiesPentagon_zmod2_both_signs :
    SatisfiesPentagon fusion
        (fSymbol (cyclicBicharacter 2)
          (cyclicTau 2 1)) ∧
      SatisfiesPentagon fusion
        (fSymbol (cyclicBicharacter 2)
          (cyclicTau 2 (-1))) ∧
      cyclicTau 2 1 ≠ cyclicTau 2 (-1) := by
  refine ⟨cyclic_pentagon 2 1,
    cyclic_pentagon 2 (-1), ?_⟩
  intro heq
  have hsqrt : (Real.sqrt (2 : ℕ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  have hmul := congrArg (· * (Real.sqrt (2 : ℕ) : ℂ)) heq
  dsimp only [cyclicTau_apply] at hmul
  rw [div_mul_cancel₀ _ hsqrt, div_mul_cancel₀ _ hsqrt] at hmul
  norm_num at hmul

/-- Positive pentagon coherence witnesses on `ZMod 3` for both `ε = 1` and `ε = -1`. -/
theorem satisfiesPentagon_zmod3_both_signs :
    SatisfiesPentagon fusion
        (fSymbol (cyclicBicharacter 3)
          (cyclicTau 3 1)) ∧
      SatisfiesPentagon fusion
        (fSymbol (cyclicBicharacter 3)
          (cyclicTau 3 (-1))) :=
  ⟨cyclic_pentagon 3 1, cyclic_pentagon 3 (-1)⟩

/-- **Sharpness witness 1**: omitting the `1 / √N` normalization (`τ = 1`) for `2 ≤ N` violates the
Moore–Seiberg pentagon equation. -/
theorem not_satisfiesPentagon_zmod_tau_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    ¬ SatisfiesPentagon fusion
      (fSymbol (cyclicBicharacter N) (1 : ℂ)) := by
  intro hp
  have hpair := (pentagon_iff (cyclicBicharacter N) 1 fun a ↦
    ⟨IsSymmetricBicharacter.map_zero_left a, IsSymmetricBicharacter.map_zero_right a⟩).mp hp
  have hc := hpair.card_mul_sq
  rw [ZMod.card, one_pow, mul_one] at hc
  have hN1 : N = 1 := by simpa using hc
  omega

/-- Modified `F`-symbol replacing `(χ e m)⁻¹` by the uninverted phase `χ e m` in the four-duality
sector `[F^{duality, duality, duality}_{duality}]_{grp e, grp m}`. -/
def flippedFSymbol {A k : Type*} [AddCommGroup A] [DecidableEq A] [CommRing k]
    (χ : A → A → kˣ) (τ : k) (x₁ x₂ x₃ x₄ p q : Label A) : k :=
  if fusion x₁ x₂ p ≠ 0 ∧ fusion p x₃ x₄ ≠ 0 ∧
      fusion x₂ x₃ q ≠ 0 ∧ fusion x₁ q x₄ ≠ 0 then
    match x₁, x₂, x₃, x₄, p, q with
    | .grp a, .duality, .grp b, .duality, .duality, .duality => ((χ a b : kˣ) : k)
    | .duality, .grp a, .duality, .grp b, .duality, .duality => ((χ a b : kˣ) : k)
    | .duality, .duality, .duality, .duality, .grp e, .grp m => τ * ((χ e m : kˣ) : k)
    | _, _, _, _, _, _ => 1
  else 0

@[simp, grind =] theorem flippedFSymbol_duality_four_grp_grp
    {A k : Type*} [AddCommGroup A] [DecidableEq A] [CommRing k]
    (χ : A → A → kˣ) (τ : k) (e m : A) :
    flippedFSymbol χ τ .duality .duality .duality .duality (.grp e) (.grp m) =
      τ * ((χ e m : kˣ) : k) := by simp [flippedFSymbol]

/-- **Sharpness witness 2**: replacing `(χ e m)⁻¹` by `χ e m` in `F^{duality, duality, duality}`
violates the Moore–Seiberg pentagon equation on `ZMod 3` for every scalar `τ : ℂ` (in particular
for `τ = ± 1 / √3`). -/
theorem not_satisfiesPentagon_zmod3_flipped_phase (τ : ℂ) :
    ¬ SatisfiesPentagon fusion
      (flippedFSymbol (cyclicBicharacter 3) τ) := by
  intro hp
  by_cases hτ : τ = 0
  · subst hτ
    have h0 := hp .duality .duality .duality .duality (.grp 0) (.grp 0) .duality (.grp 0) .duality
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [sum_label] at h0
    simp [flippedFSymbol] at h0
  · have h1 := hp (.grp 1) .duality .duality .duality .duality .duality (.grp 1) (.grp 1) .duality
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [sum_eq_grp 0 _ (by simp [flippedFSymbol]) fun m hm ↦ by
      have hne : (1 : ZMod 3) + m ≠ 1 := by simpa using hm
      have h0 : flippedFSymbol (cyclicBicharacter 3) τ
          (.grp 1) .duality .duality (.grp 1) .duality (.grp m) = 0 := by
        simp [flippedFSymbol, hne]
      simp [h0]] at h1
    have hL : flippedFSymbol (cyclicBicharacter 3) τ
          .duality .duality .duality .duality (.grp 1) (.grp 1) *
        flippedFSymbol (cyclicBicharacter 3) τ
          (.grp 1) .duality (.grp 1) .duality .duality .duality =
        τ * (ZMod.stdAddChar (1 : ZMod 3) * ZMod.stdAddChar (1 : ZMod 3)) := by
      simp only [flippedFSymbol, fusion_duality_duality_grp,
        fusion_grp_duality_duality, fusion_duality_grp_duality,
        ne_eq, one_ne_zero, not_false_eq_true, and_self, ↓reduceIte,
        coe_cyclicBicharacter_eq_stdAddChar, mul_one, mul_assoc]
    have hR : flippedFSymbol (cyclicBicharacter 3) τ
          (.grp 1) .duality .duality (.grp 1) .duality (.grp 0) *
        flippedFSymbol (cyclicBicharacter 3) τ
          (.grp 1) (.grp 0) .duality .duality (.grp 1) .duality *
        flippedFSymbol (cyclicBicharacter 3) τ
          .duality .duality .duality .duality (.grp 0) (.grp 1) = τ := by
      simp [flippedFSymbol,
        IsSymmetricBicharacter.map_zero_left (χ := cyclicBicharacter 3)]
    rw [hL, hR, ← AddChar.map_add_eq_mul] at h1
    have hchar : ZMod.stdAddChar ((1 : ZMod 3) + 1) = ZMod.stdAddChar (0 : ZMod 3) := by
      rw [(ZMod.stdAddChar (N := 3)).map_zero_eq_one]
      exact mul_left_cancel₀ hτ (by simpa using h1)
    have h20 : ((1 : ZMod 3) + 1) = 0 := ZMod.injective_stdAddChar hchar
    exact (by decide : ((1 : ZMod 3) + 1) ≠ 0) h20

end ZModSpecialization

end CatLib.TambaraYamagami
