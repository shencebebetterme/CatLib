/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:18:32 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Forms.Channel
public import Mathlib.Data.Fin.VecNotation

/-! # Propagating positivity across two channels

If the compression of a unitary operator to one of two orthogonal
lines has norm strictly below one, positivity on that line forces
positivity on the other. This calculation does not assume that the
ambient form has a real signature.
-/

@[expose] public section
noncomputable section
namespace CatLib.ContravariantTensor.Channel
open CategoryTheory Category Limits
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] {D : ContravariantTensor C}
  {X Y : C} [Simple X] {p : D.Form X} {q : D.Form Y} {c : ℂˣ}
  (v : D.Channel p q 1) (w : D.Channel p q c)

private theorem coordinates (r : w.i ≫ v.r = 0) (rank : Module.finrank ℂ (X ⟶ Y) = 2)
    (f : X ⟶ Y) : ∃ a b : ℂ, a • v.i + b • w.i = f := by
  have li : LinearIndependent ℂ ![v.i,w.i] := by
    refine linearIndependent_fin2.mpr ⟨?_,?_⟩
    · change w.i ≠ 0
      exact fun eq => id_nonzero _ (by rw [← w.retract,eq,zero_comp])
    intro a eq
    change a • w.i = v.i at eq
    exact id_nonzero X (by rw [← v.retract,← eq,Linear.smul_comp,r,smul_zero])
  have all := li.span_eq_top_of_card_eq_finrank (by rw [rank,Fintype.card_fin])
  change Submodule.span ℂ (Set.range (Matrix.vecCons v.i (Matrix.vecCons w.i _))) = ⊤ at all
  rw [Matrix.range_cons_cons_empty] at all
  exact Submodule.mem_span_pair.mp (all.symm ▸ (Submodule.mem_top : f ∈ (⊤ : Submodule ℂ _)))

private theorem scalar_positive {a b : ℂ} (ha : ‖a‖ < 1)
    (eq : 1 = (Complex.normSq a : ℂ) + Complex.normSq b * (c : ℂ)) :
    ∃ u : ℝ, 0 < u ∧ (c : ℂ) = u := by
  have u : 0 < 1 - Complex.normSq a := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg a]
  have h : (c : ℂ) * Complex.normSq b = ((1 - Complex.normSq a : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,eq,mul_comm,add_sub_cancel_left]
  have n : 0 < Complex.normSq b := by
    by_contra! hn
    rw [le_antisymm hn (Complex.normSq_nonneg b),Complex.ofReal_zero,mul_zero] at h
    exact u.ne' (Complex.ofReal_eq_zero.mp h.symm)
  refine ⟨(1-Complex.normSq a)/Complex.normSq b,div_pos u n,?_⟩
  rw [Complex.ofReal_div,eq_div_iff (Complex.ofReal_ne_zero.mpr n.ne')]
  exact h

/-- A strict compression bound transfers positivity to the other channel. -/
theorem positive_of_unitary (l : v.i ≫ w.r = 0) (r : w.i ≫ v.r = 0)
    (rank : Module.finrank ℂ (X ⟶ Y) = 2) (U : Y ≅ Y)
    (unitary : D.adj q q U.hom = U.inv)
    (bound : ∀ a : ℂ, v.i ≫ U.hom ≫ v.r = a • 𝟙 X → ‖a‖ < 1) :
    ∃ u : ℝ, 0 < u ∧ (c : ℂ) = u := by
  obtain ⟨a,b,h⟩ := coordinates v w r rank (v.i ≫ U.hom)
  have ha := bound a (by
    rw [← assoc,← h,Preadditive.add_comp,Linear.smul_comp,Linear.smul_comp,
      v.retract,r,smul_zero,add_zero])
  have m : (a • v.i + b • w.i) ≫ v.r = a • 𝟙 X := by
    rw [Preadditive.add_comp,Linear.smul_comp,Linear.smul_comp,v.retract,r,smul_zero,add_zero]
  have n : (a • v.i + b • w.i) ≫ w.r = b • 𝟙 X := by
    rw [Preadditive.add_comp,Linear.smul_comp,Linear.smul_comp,l,w.retract,smul_zero,zero_add]
  have norm : (a • v.i + b • w.i) ≫ D.adj p q (a • v.i + b • w.i) = 𝟙 X := by
    rw [h,D.adj_comp p q,unitary,v.isometry_i,assoc,Iso.hom_inv_id_assoc,v.retract]
  rw [D.adj_add,D.adj_smul,D.adj_smul,v.isometry_i,w.adj_i,Preadditive.comp_add,
    Linear.comp_smul,Linear.comp_smul,Linear.comp_smul,m,n,
    smul_smul,smul_smul,smul_smul] at norm
  apply scalar_positive (b := b) ha
  apply smul_left_injective ℂ (id_nonzero X)
  change (1 : ℂ) • 𝟙 X = _ • 𝟙 X
  rw [one_smul,add_smul,← Complex.mul_conj,← Complex.mul_conj]
  rw [mul_comm a,mul_comm b, mul_right_comm (conj b)]
  exact norm.symm

end CatLib.ContravariantTensor.Channel
