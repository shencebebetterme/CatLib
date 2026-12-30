/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:15:55 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Forms.Extension
public import CatLib.FusionCategory.Grothendieck.FusionDuality
public import CatLib.CategoryTheory.Semisimple.SimpleSubobjects
public import Mathlib.Analysis.Real.Sqrt

/-! # Adjoint coefficients of simple summands

A multiplicity-one inclusion between objects with arbitrary forms has
a nonzero adjoint coefficient. It need not be real at this stage.
Positive coefficients give isometric inclusions by rescaling.
-/

@[expose] public section
noncomputable section
namespace CatLib.ContravariantTensor
open CategoryTheory Category Limits MonoidalCategory MonoidalLinear
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] {D : ContravariantTensor C}
  {X Y Z : C} {p : D.Form X} {q : D.Form Y} {r : D.Form Z} {c d : ℂˣ}

/-- A summand in which the adjoint of the inclusion is a specified
nonzero scalar multiple of the projection. -/
structure Channel (D : ContravariantTensor C) {X Y : C} (p : D.Form X)
    (q : D.Form Y) (c : ℂˣ) extends Retract X Y where
  adj_i : D.adj p q i = (c : ℂ) • r
  adj_r : D.adj q p r = ((c : ℂ)⁻¹) • i

/-- Isometric summands are allowed to have multiplicity greater than one. -/
def Isometric (D : ContravariantTensor C) {X Y : C} (p : D.Form X) (q : D.Form Y) :=
  Nonempty (D.Channel p q 1)

/-- A one-dimensional channel always has a well-defined adjoint coefficient. -/
theorem channel_of_rank (p : D.Form X) (q : D.Form Y) [Simple X]
    (h : Module.finrank ℂ (X ⟶ Y) = 1) : ∃ c, Nonempty (D.Channel p q c) := by
  obtain ⟨v⟩ := ((IsMultifusionCategory.semisimple (k := ℂ) Y).retract_iff_finrank_pos ℂ
    (Z := X)).mpr (by rw [h]; decide)
  have n : v.i ≠ 0 := fun e => id_nonzero _ (by rw [← v.retract,e,zero_comp])
  have m : v.r ≠ 0 := fun e => id_nonzero _ (by rw [← v.retract,e,comp_zero])
  have hs := (simple_hom_finrank_swap ℂ X Y).symm.trans h
  obtain ⟨a,ha⟩ := (finrank_eq_one_iff_of_nonzero' _ m).mp hs (D.adj p q v.i)
  obtain ⟨b,hb⟩ := (finrank_eq_one_iff_of_nonzero' _ n).mp h (D.adj q p v.r)
  have ab : b * a = 1 := by
    apply smul_left_injective ℂ (id_nonzero X)
    change (b * a) • 𝟙 X = (1 : ℂ) • 𝟙 X
    rw [← smul_smul,one_smul,← v.retract,← Linear.comp_smul,← Linear.smul_comp,
      ha,hb,← D.adj_comp p q,v.retract,adj_id]
  have eq : b = a⁻¹ := eq_inv_of_mul_eq_one_left ab
  exact ⟨Units.mk0 a (right_ne_zero_of_mul_eq_one ab),⟨v,ha.symm,hb.symm.trans (congrArg (· • v.i) eq)⟩⟩

namespace Channel

theorem projector (v : D.Channel p q c) :
    D.adj q q (v.r ≫ v.i) = v.r ≫ v.i := by
  rw [D.adj_comp q p,v.adj_i,v.adj_r,Linear.smul_comp,Linear.comp_smul,smul_smul,
    mul_inv_cancel₀ (Units.ne_zero c),one_smul]

theorem isometry_i (v : D.Channel p q 1) : D.adj p q v.i = v.r := by
  simpa using v.adj_i

theorem isometry_r (v : D.Channel p q 1) : D.adj q p v.r = v.i := by
  simpa using v.adj_r

/-- Two successive adjoint coefficients multiply. -/
def compose (v : D.Channel p q c) (w : D.Channel q r d) : D.Channel p r (c * d) where
  toRetract := v.toRetract.trans w.toRetract
  adj_i := by
    rw [Retract.trans_i,Retract.trans_r,D.adj_comp p q,v.adj_i,w.adj_i,
      Linear.smul_comp,Linear.comp_smul,smul_smul,Units.val_mul,mul_comm]
  adj_r := by
    rw [Retract.trans_i,Retract.trans_r,D.adj_comp r q,v.adj_r,w.adj_r,
      Linear.smul_comp,Linear.comp_smul,smul_smul,Units.val_mul,mul_inv]

/-- Extending a channel by an identity strand leaves its coefficient unchanged. -/
def whisker (v : D.Channel p q c) (r : D.Form Z) :
    D.Channel (D.tensor p r) (D.tensor q r) c where
  i := v.i ▷ Z
  r := v.r ▷ Z
  retract := by rw [← comp_whiskerRight,v.retract,id_whiskerRight]
  adj_i := by
    rw [← tensorHom_id,D.adj_tensor,v.adj_i,D.adj_id,tensorHom_id,smul_whiskerRight]
  adj_r := by
    rw [← tensorHom_id,D.adj_tensor,v.adj_r,D.adj_id,tensorHom_id,smul_whiskerRight]

/-- A positive coefficient allows normalization by its positive square root. -/
theorem normalize (v : D.Channel p q c)
    (h : ∃ a : ℝ, 0 < a ∧ (c : ℂ) = a) : D.Isometric p q := by
  obtain ⟨a,ha,e⟩ := h
  let b : ℂ := (Real.sqrt a : ℂ)
  have n : b ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne'
  have b2 : (c : ℂ) = b * b := by
    rw [e]
    unfold b
    exact_mod_cast (Real.mul_self_sqrt ha.le).symm
  have s : conj b = b := Complex.conj_ofReal _
  refine ⟨{ i := b⁻¹ • v.i
            r := b • v.r
            retract := ?_
            adj_i := ?_
            adj_r := ?_ }⟩
  · rw [Linear.smul_comp,Linear.comp_smul,smul_smul,inv_mul_cancel₀ n,one_smul,v.retract]
  · rw [D.adj_smul,map_inv₀,s,v.adj_i,smul_smul,b2,inv_mul_cancel_left₀ n]
    simp
  · rw [D.adj_smul,s,v.adj_r,smul_smul,b2,mul_inv,mul_inv_cancel_left₀ n]
    simp

end Channel

theorem Isometric.preserves {s : D.SimpleForms} (h : D.Isometric p q) (u : D.Preserves s q) :
    D.Preserves s p := by
  obtain ⟨v⟩ := h
  exact u.retract v.toRetract v.isometry_i v.isometry_r

end CatLib.ContravariantTensor
