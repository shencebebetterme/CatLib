/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:25:09 +08:00
-/
module

public import CatLib.Models.SlTwo.AdjointSix.Frame
public import CatLib.FusionCategory.FSymbol.Braided
public import CatLib.FusionCategory.Braid.GeneratorComparison

/-! # The two possible crossings at level six

For the generator `X`, write `r` for the crossing eigenvalue on the
`X`-channel of its square. The hexagon on the two-dimensional block
gives `r² + λ r + 1 = 0` and recovers both other channels. Since every
simple is a retract of the cube, the resulting eigenvalue recognizes the
braiding on the entire tensor category.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointSix.Frame
open CategoryTheory MonoidalCategory FSymbol
set_option backward.isDefEq.respectTransparency false

private theorem solve {r t z a : ℂ} (sq : a^2 = 2) (nz : t ≠ 0)
    (u : (-a / 2) * t * (-a / 2) + (-a / 2) * z * (-a / 2) = r * (-a / 2) * r)
    (v : (-a / 2) * t * (-a / 2) + (-a / 2) * z * (a / 2) = r * (-a / 2) * t)
    (w : (-a / 2) * t * (-a / 2) + (a / 2) * z * (a / 2) = t * (a / 2) * t) :
    r^2 + a*r + 1 = 0 ∧ t = r + a := by
  have na : a ≠ 0 := by intro e; rw [e] at sq; norm_num at sq
  have sum : r^2 + t^2 = 0 := by
    apply mul_left_cancel₀ na
    linear_combination 2*u - 2*w
  have e : t = r + a := by
    apply mul_left_cancel₀ nz
    apply mul_left_cancel₀ na
    linear_combination a*sum - 2*u - 2*v
  rw [e] at sum
  exact ⟨by linear_combination sum/2 - sq/2,e⟩

variable {C : Type*} [Category* C] [FusionCategory ℂ C] {e : Label ≃ SimpleClass C}
    (P : Frame e)

theorem cubic_paths : ∀ j, ∃ x, allows 2 2 x ∧ allows 2 x j := by decide

/-- All simples occur in the third tensor power. -/
theorem cover (i : SimpleClass C) :
    Nonempty (Retract i.rep (ActionLink.level (P.R.X 2) 3)) := by
  obtain ⟨j,rfl⟩ := e.surjective i
  obtain ⟨x,hx,hj⟩ := cubic_paths j
  let V := P.R.X 2
  let r₁ : Retract V (ActionLink.level V 1) := Retract.ofIso (ρ_ V).symm
  have step {m n : Label} (p : allows 2 m n) : Retract (P.R.X n) (V ⊗ P.R.X m) :=
    ⟨P.R.v 2 m n,P.R.w 2 m n,P.R.v_w _ _ _ p⟩
  let r₂ : Retract (P.R.X x) (ActionLink.level V 2) :=
    (step hx).trans (r₁.map (tensorLeft V))
  exact ⟨(Retract.ofIso (eqToIso (congrFun P.labels j).symm)).trans
    ((step hj).trans (r₂.map (tensorLeft V)))⟩

/-- The three coefficients of the crossing on the generating square,
extended by zero at the missing label. -/
def coefficient (b : BraidedCategory C) (i : Label) : ℂ :=
  letI := b
  P.R.rSymbol 2 2 i

theorem inverse (b : BraidedCategory C) :
    P.coefficient b 2 * P.coefficient (@reverseBraiding C _ _ b) 2 = 1 := by
  let := b
  exact P.R.rSymbol_mul_rSymbolInv (s := 2) (t := 2) (u := 2) (by decide)

theorem zero (b : BraidedCategory C) : P.coefficient b 0 = P.coefficient b 2 ^ 2 := by
  let := b
  have h := P.adm
  have s := h.solution P.pivots
  change P.R.rSymbol 2 2 0 = P.R.rSymbol 2 2 2 ^ 2
  simpa [Fin.sum_univ_four,h.off 2 2 2 0 2 0,h.off 2 2 2 0 2 1,
    h.off 2 2 2 0 2 3,s.t,sq] using P.R.rSymbol_hexagon 2 2 2 0 2 2

theorem one (b : BraidedCategory C) : P.coefficient b 1 = 0 := by
  let := b
  exact P.R.rSymbol_eq_zero (s := 2) (t := 2) (u := 1) (by decide)

theorem crossing (h : categoryTable ℂ e = rule) (b : BraidedCategory C) :
    (P.coefficient b 2)^2 + parameter e h * P.coefficient b 2 + 1 = 0 ∧
      P.coefficient b 3 = P.coefficient b 2 + parameter e h := by
  let := b
  have m := P.adm
  have s := m.solution P.pivots
  have a : 1 + P.R.fSymbol 2 2 2 2 0 0 = parameter e h := by
    rw [vacuum e h P]; ring
  have nz := P.R.rSymbol_mul_rSymbolInv (s := 2) (t := 2) (u := 3) (by decide)
  refine solve (z := P.R.rSymbol 2 3 3) (quadratic e h)
    (left_ne_zero_of_mul (nz.symm ▸ one_ne_zero)) ?_ ?_ ?_
  · simpa only [Fin.sum_univ_four,m.off 2 2 2 3 2 0,m.off 2 2 2 3 2 1,
      zero_mul,zero_add,s.d,s.e,s.h,a,coefficient] using P.R.rSymbol_hexagon 2 2 2 3 2 2
  · simpa only [Fin.sum_univ_four,m.off 2 2 2 3 2 0,m.off 2 2 2 3 2 1,
      zero_mul,zero_add,s.d,s.e,s.z,a,coefficient] using P.R.rSymbol_hexagon 2 2 2 3 2 3
  · simpa only [Fin.sum_univ_four,m.off 2 2 2 3 3 0,m.off 2 2 2 3 3 1,
      zero_mul,zero_add,s.e,s.h,s.z,a,coefficient] using P.R.rSymbol_hexagon 2 2 2 3 3 3

theorem injective (h : categoryTable ℂ e = rule) :
    Function.Injective (fun b => P.coefficient b 2) := by
  intro b c w
  have same (i : Label) : P.coefficient b i = P.coefficient c i := by
    fin_cases i
    · exact (P.zero b).trans ((congrArg (· ^ 2) w).trans (P.zero c).symm)
    · exact (P.one b).trans (P.one c).symm
    · exact w
    · exact (P.crossing h b).2.trans
        ((congrArg (· + parameter e h) w).trans (P.crossing h c).2.symm)
  have sum (d : BraidedCategory C) :
      (@BraidedCategory.braiding C _ _ d (P.R.X 2) (P.R.X 2)).hom =
        ∑ i, P.coefficient d i • (P.R.w 2 2 i ≫ P.R.v 2 2 i) := by
    let := d
    exact P.R.braiding_eq_sum 2 2
  apply braiding_ext_of_levels (k := ℂ) (X := P.R.X 2) (fun i => ⟨3,P.cover i⟩)
  simp only [sum,same]

include P

theorem reverse_ne (h : categoryTable ℂ e = rule) (b : BraidedCategory C) :
    @reverseBraiding C _ _ b ≠ b := by
  intro w
  have u := P.inverse b
  rw [w,← sq] at u
  have p : parameter e h * P.coefficient b 2 = -2 := by
    linear_combination (P.crossing h b).1 - u
  have q := congrArg (fun a : ℂ => a^2) p
  simp only [mul_pow,u,quadratic e h] at q
  norm_num at q

theorem dichotomy (h : categoryTable ℂ e = rule) (b c : BraidedCategory C) :
    c = b ∨ c = @reverseBraiding C _ _ b := by
  by_cases w : P.coefficient c 2 = P.coefficient b 2
  · exact .inl (P.injective h w)
  apply Or.inr
  apply P.injective h
  apply mul_left_cancel₀ (left_ne_zero_of_mul (show
      P.coefficient b 2 * P.coefficient (@reverseBraiding C _ _ b) 2 ≠ 0 by
        rw [P.inverse b]; exact one_ne_zero))
  have sum : P.coefficient c 2 + P.coefficient b 2 + parameter e h = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr w)
    linear_combination (P.crossing h c).1 - (P.crossing h b).1
  rw [P.inverse b]
  linear_combination P.coefficient b 2 * sum - (P.crossing h b).1

end CatLib.RankFour.AdjointSix.Frame
