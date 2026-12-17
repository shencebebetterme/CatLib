/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:09:14 +08:00
-/
module

public import CatLib.Modular.GroupPresentation
public import Mathlib.GroupTheory.GroupExtension.Basic

/-! # Rational central extensions of the closed torus group -/

@[expose] public section
namespace CatLib.ModularFunctor
open Matrix Matrix.SpecialLinearGroup ModularGroup Multiplicative
open scoped MatrixGroups

variable {G H : Type*} [Group G] [Group H]

/-- A central rational correction to `x` can prescribe its `n`-th power
whenever the desired power agrees after projection. -/
private theorem adjust_lift (E : GroupExtension (Multiplicative ℚ) H G)
    (central : ∀ r x, Commute (E.inl r) x)
    (x y : H) (n : ℕ) (hn : n ≠ 0) (h : E.rightHom x ^ n = E.rightHom y) :
    ∃ a, E.rightHom a = E.rightHom x ∧ a ^ n = y := by
  have mem : y * (x ^ n)⁻¹ ∈ E.inl.range := by
    rw [E.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, map_pow, h,
      mul_inv_cancel]
  obtain ⟨r,hr⟩ := mem
  let c := ofAdd (r.toAdd / (n : ℚ))
  have hc : c ^ n = r := by
    apply Multiplicative.toAdd.injective
    simp [c, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn : (n : ℚ) ≠ 0)]
  refine ⟨E.inl c * x, by rw [map_mul, E.rightHom_inl, one_mul], ?_⟩
  rw [(central c x).mul_pow, ← map_pow, hc, hr, inv_mul_cancel_right]

/-- Every central extension of SL₂(ℤ) by the additive rationals splits.
Lift S and ST in that order, imposing the two relations by extracting
fourth and third roots in the central kernel. -/
theorem rational_torus_splits (E : GroupExtension (Multiplicative ℚ) H SL(2,ℤ))
    (central : ∀ r x, Commute (E.inl r) x) : Nonempty E.Splitting := by
  obtain ⟨x,hx⟩ := E.rightHom_surjective S
  obtain ⟨y,hy⟩ := E.rightHom_surjective (S * T)
  obtain ⟨a,ha,h4⟩ := adjust_lift E central x 1 4 (by decide)
    (by rw [hx,map_one]; decide)
  rw [hx] at ha
  obtain ⟨b,hb,h3⟩ := adjust_lift E central y (a^2) 3 (by decide)
    (by rw [hy,map_pow,ha]; decide)
  rw [hy] at hb
  obtain ⟨σ,hs,ht⟩ := ModularGroupPresentation.exists_hom a (a⁻¹*b) h4
    (by rw [mul_inv_cancel_left,h3])
  have e : E.rightHom.comp σ = MonoidHom.id _ := by
    apply MonoidHom.eq_of_eqOn_dense SpecialLinearGroup.SL2Z_generators
    intro g hg
    rcases hg with rfl|hg
    · exact (congrArg E.rightHom hs).trans ha
    · obtain rfl : g = T := Set.mem_singleton_iff.mp hg
      simp only [MonoidHom.comp_apply, ht, map_mul, map_inv, ha, hb, inv_mul_cancel_left,
        MonoidHom.id_apply]
  exact ⟨{ σ with rightInverse_rightHom := fun g => DFunLike.congr_fun e g }⟩

end CatLib.ModularFunctor
