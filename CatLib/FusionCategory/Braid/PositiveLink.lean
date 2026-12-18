/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:25:49 +08:00
-/
module

public import CatLib.FusionCategory.Braid.IndexTwo
public import CatLib.FusionCategory.Witt.Positive
public import CatLib.FusionCategory.Dimension.BurnsideLink

/-! # Detecting centralizing pairs by a positive ribbon -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
local notation "L" => SimpleClass C
local notation "d" => (fun i : L => fusionFPDim ℂ (SimpleClass.rep i))

/-- Equality in the dimension bound for a Hopf link, with phase one,
detects centralization without a nondegeneracy assumption. -/
theorem PositiveRibbon.centralizes_of_link {r : RibbonStructure C} (pr : PositiveRibbon r)
    (i j : L) (link : r.sMatrix ℂ i j = (d i : ℂ) * d j) : Centralizes i.rep j.rep := by
  let := SimpleClass.fintype ℂ C
  let t := Vafa.twistUnit ℂ r
  let z (l : L) := ((t l / (t i * t j) : ℂˣ) : ℂ)
  let n (l : L) := fusionMultiplicity ℂ i.rep j.rep l.rep
  let w (l : L) := (n l : ℝ) * d l
  have un (l : L) : ‖z l‖ = 1 := by
    simp only [z,Units.val_div_eq_div_val,Units.val_mul]
    change ‖twistScalar ℂ r l / (twistScalar ℂ r i * twistScalar ℂ r j)‖ = _
    simp [ribbonTwist_norm_one]
  have mass : ∑ l, w l = d i * d j := fpDim_mul_simple ℂ i j
  have total : ∑ l, (w l : ℂ) * z l = ↑(∑ l, w l) := by
    rw [mass,Complex.ofReal_mul,←link]
    have bal := sMatrix_balancing_sum_over ℂ r i j
    simp_rw [pr.dimension] at bal
    simp only [z,Units.val_div_eq_div_val,Units.val_mul]
    change ∑ l, (w l : ℂ) * (twistScalar ℂ r l / (twistScalar ℂ r i * twistScalar ℂ r j)) = _
    simp only [mul_div_assoc',← Finset.sum_div]
    have ntwist (l) : twistScalar ℂ r l ≠ 0 := (t l).ne_zero
    rw [div_eq_iff (mul_ne_zero (ntwist i) (ntwist j)),mul_comm (r.sMatrix ℂ i j),bal]
    exact Finset.sum_congr rfl fun l _ => by simp only [w,n,Complex.ofReal_mul,Complex.ofReal_natCast]; ring
  have re : ∑ l, w l * (z l).re = ∑ l, w l := by
    simpa [Complex.re_sum,Complex.mul_re] using congrArg Complex.re total
  have each (l : L) : w l * (z l).re ≤ w l := by
    have nn : 0 ≤ w l := mul_nonneg (Nat.cast_nonneg _) (fusionFPDim_rep_pos ℂ l).le
    simpa using mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans_eq (un l)) nn
  change (doubleBraiding i.rep j.rep).hom = 𝟙 _
  apply Semisimple.map_ext_simple (𝟭 C) (IsMultifusionCategory.semisimple (k := ℂ) _)
  intro l f
  by_cases hf : f = 0
  · simp [hf]
  have hn : 0 < n l := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f,hf⟩
  have pos : 0 < w l := mul_pos (Nat.cast_pos.mpr hn) (fusionFPDim_rep_pos ℂ l)
  have eq := (Finset.sum_eq_sum_iff_of_le (fun l _ => each l)).mp re l (Finset.mem_univ _)
  have ur : (z l).re = 1 := by nlinarith
  have ui : (z l).im = 0 := by nlinarith [Complex.sq_norm_sub_sq_re (z l),un l]
  have one : z l = 1 := Complex.ext ur ui
  change f ≫ _ = f ≫ 𝟙 _
  simpa only [SimpleClass.of_rep,show ((Vafa.twistUnit ℂ r l / (Vafa.twistUnit ℂ r i * Vafa.twistUnit ℂ r j) : ℂˣ) : ℂ) = z l from rfl,one,one_smul,Category.comp_id] using
    Vafa.doubleBraiding_channel ℂ r f

end CatLib.FusionCenter
