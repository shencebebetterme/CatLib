/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:49:17 +08:00
-/
module

public import CatLib.Models.WZW.SmallLevels

/-! # The level-one `F₄` model

The fundamental weight at the short end of the Dynkin diagram has
Casimir `12` and conformal weight `3/5`. Reversing the Fibonacci braiding
and inverting its twist gives precisely this ribbon structure. Computing
the ribbon traces again shows that the S-matrix remains unchanged.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace CatLib.Fibonacci.Reverse

/-- Retain the Fibonacci channels and F-symbols. A fresh name for the
recoupling keeps the two braidings separate in typeclass search. -/
def recoupling : channels.Recoupling ℂ := Fibonacci.recoupling

abbrev Category := recoupling.Space

instance rigid : RigidCategory Category := Fibonacci.rigidCategory
instance fusion : FusionCategory ℂ Category := FusionCategory.ofExisting ℂ Category
instance braided : BraidedCategory Category := reverseBraiding Fibonacci.Category

/-- Reverse the crossing by taking the inverse of the opposite exchange. -/
def R (a b c : Label) : ℂ := (Fibonacci.R b a c)⁻¹

theorem crossing_eq (X Y : Category) :
    (β_ X Y).hom = channels.crossingHom R X Y := rfl

def twist (a : Label) : ℂˣ := (Fibonacci.twist a)⁻¹

theorem balancing (a b c : Label) (h : channels.allows a b c) :
    (twist c : ℂ) = (twist a : ℂ) * (twist b : ℂ) * R a b c * R b a c := by
  simp only [twist, R, Units.val_inv_eq_inv_val, Fibonacci.balancing a b c h, mul_inv]
  ring

theorem twist_dual (a b : Label) (h : channels.allows a b channels.unit) : twist a = twist b :=
  congrArg Inv.inv (Fibonacci.twist_dual a b h)

def ribbon : RibbonStructure Category :=
  recoupling.ribbon R twist crossing_eq channels_symmetric balancing twist_dual

theorem twist_mul_R (a : Label) : (twist a : ℂ) * R a a .vacuum = 1 := by
  rw [twist, Units.val_inv_eq_inv_val, R, ← mul_inv, Fibonacci.twist_mul_R, inv_one]

/-- The factors introduced by the inverse twist and exchange cancel. -/
theorem trace_line (a : Label) :
    (ribbon.trace (𝟙 (show Category from GradedVec.line ℂ a))).asHom =
      dimension a • 𝟙 (𝟙_ Category) :=
  recoupling.ribbon_trace_line_of_vacuum R twist crossing_eq channels_symmetric
    balancing twist_dual a (by cases a <;> rfl) (dimension a) (dimension_mul_F a) (twist_mul_R a)

theorem R_eq_zero_of_forbidden (a b c : Label) (h : ¬ channels.allows a b c) : R a b c = 0 := by
  rw [R, Fibonacci.R_eq_zero_of_forbidden b a c (by rwa [channels_symmetric]), inv_zero]

/-- The inverse exchange phase satisfies the same reciprocal polynomial. -/
theorem S_eq_braiding_sum (a b : Label) :
    S a b = ∑ c, R a b c * R b a c * dimension c := by
  have h : q⁻¹ ^ 2 = -u * q⁻¹ - 1 := by
    field_simp [q_ne_zero]
    linear_combination q_sq
  rw [sum_labels]
  cases a <;> cases b <;> simp [S, R, Fibonacci.R, braiding, allowed, dimension, ← inv_pow]
  grind [u_sq]

theorem sMatrix_eq :
    (ribbon.sMatrix ℂ).submatrix (GradedVec.simpleClassEquiv ℂ) (GradedVec.simpleClassEquiv ℂ) = S :=
  recoupling.sMatrix_eq_of_line_traces ribbon R channels_symmetric crossing_eq R_eq_zero_of_forbidden
    dimension trace_line S S_eq_braiding_sum

theorem isModular : ribbon.IsModular ℂ :=
  recoupling.isModular_of_line_traces ribbon R channels_symmetric crossing_eq R_eq_zero_of_forbidden
    dimension trace_line S S_eq_braiding_sum S_det_ne_zero

instance modular : ModularTensorCategory ℂ Category := by
  letI : BraidedFusionCategory ℂ Category := .ofExisting ℂ Category
  letI : PremodularCategory ℂ Category := .ofRibbon ℂ ribbon
  exact .ofModular ℂ isModular

end CatLib.Fibonacci.Reverse

namespace CatLib.WZW.F4LevelOne

abbrev Label := Weight .F₄ 1

/-- The fundamental at the short end of the `F₄` diagram. -/
def ω₄ : Label := ⟨![0,0,0,1], by decide⟩

/-- Only the fourth comark is one. -/
theorem cases_weight (a : Label) : a = Weight.vacuum _ _ ∨ a = ω₄ := by
  have h : 2 * a.val 0 + 3 * a.val 1 + 2 * a.val 2 + a.val 3 ≤ 1 := by
    have h := a.property
    change (∑ i : Fin 4, DynkinType.F₄.comark i * a.val i) ≤ 1 at h
    simpa [Fin.sum_univ_succ, DynkinType.comark, add_assoc] using h
  have h₀ : a.val 0 = 0 := by omega
  have h₁ : a.val 1 = 0 := by omega
  have h₂ : a.val 2 = 0 := by omega
  rcases (show a.val 3 = 0 ∨ a.val 3 = 1 by omega) with h₃ | h₃
  · left
    apply Subtype.ext
    funext i
    change Fin 4 at i
    fin_cases i <;> assumption
  · right
    apply Subtype.ext
    funext i
    change Fin 4 at i
    fin_cases i <;> assumption

def weight : Label ≃ Fibonacci.Label where
  toFun a := if a.val 3 = 0 then .vacuum else .tau
  invFun
    | .vacuum => Weight.vacuum _ _
    | .tau => ω₄
  left_inv a := by rcases cases_weight a with rfl | rfl <;> rfl
  right_inv i := by cases i <;> rfl

abbrev Category := Fibonacci.Reverse.Category

abbrev modular : ModularTensorCategory ℂ Category := Fibonacci.Reverse.modular

abbrev line (a : Label) : Category := GradedVec.line ℂ (weight a)

def labels : Label ≃ SimpleClass Category := weight.trans (GradedVec.simpleClassEquiv ℂ)

theorem rank : Nat.card (SimpleClass Category) = 2 := by
  rw [← Nat.card_congr labels, Nat.card_congr weight, Nat.card_eq_fintype_card]
  decide

def fundamentalSquare : line ω₄ ⊗ line ω₄ ≅ line (Weight.vacuum _ _) ⊞ line ω₄ :=
  Fibonacci.tauTensorTau

theorem multiplicity (a b c : Label) :
    Module.finrank ℂ (line c ⟶ line a ⊗ line b) =
      if Fibonacci.allowed (weight a) (weight b) (weight c) then 1 else 0 :=
  lineTensor_multiplicity (k := ℂ) Fibonacci.channels _ _ _

theorem trace_line (a : Label) :
    ((RibbonCategory.ribbon (C := Category)).trace (𝟙 (line a))).asHom =
      Fibonacci.dimension (weight a) • 𝟙 (𝟙_ Category) :=
  Fibonacci.Reverse.trace_line (weight a)

theorem twist_line (a : Label) :
    (RibbonCategory.ribbon (C := Category)).θ.hom.app (line a) =
      (Fibonacci.twist (weight a) : ℂ)⁻¹ • 𝟙 (line a) := by
  rw [← Units.val_inv_eq_inv_val]
  apply FusionChannels.from_line_ext
  rfl

/-- Reversal gives the phase `exp(6πi/5)` on the nontrivial simple. -/
theorem twist_fundamental :
    (RibbonCategory.ribbon (C := Category)).θ.hom.app (line ω₄) =
      Complex.exp (6 * Real.pi * Complex.I / 5) • 𝟙 (line ω₄) := by
  rw [twist_line]
  change (((Units.mk0 Fibonacci.q Fibonacci.q_ne_zero)⁻¹ ^ 2 : ℂˣ) : ℂ)⁻¹ • _ = _
  rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0, ← inv_pow,
    inv_inv, SlTwo.fibonacci_q_eq_exp, ← Complex.exp_nat_mul]
  apply congrArg (fun z : ℂ => Complex.exp z • 𝟙 (line ω₄))
  push_cast
  ring

/-- Solve the basic form equations in the simple-coroot basis. -/
theorem casimir_fundamental : ω₄.casimir = 12 := by
  have h₀ := ω₄.vector_system 0
  have h₁ := ω₄.vector_system 1
  have h₂ := ω₄.vector_system 2
  have h₃ := ω₄.vector_system 3
  rw [Weight.casimir_eq_sum]
  norm_num [DynkinType.rank, Fin.sum_univ_succ, DynkinType.corootScale, DynkinType.d,
    DynkinType.lacing, DynkinType.cartan, CartanMatrix.F₄, ω₄] at h₀ h₁ h₂ h₃ ⊢
  linarith

/-- The reverse Fibonacci twist agrees with the `F₄` basic form at shifted level ten. -/
theorem twist_casimir (a : Label) :
    (RibbonCategory.ribbon (C := Category)).θ.hom.app (line a) = a.twist • 𝟙 (line a) := by
  rcases cases_weight a with rfl | rfl
  · rw [twist_line, Weight.twist_vacuum]
    change (1 : ℂ)⁻¹ • _ = _
    rw [inv_one]
  · rw [twist_fundamental, Weight.twist, casimir_fundamental, DynkinType.dualCoxeter_F₄]
    apply congrArg (fun z : ℂ => Complex.exp z • 𝟙 (line ω₄))
    push_cast
    ring

theorem sMatrix_eq (a b : Label) :
    (RibbonCategory.ribbon (C := Category)).sMatrix ℂ (labels a) (labels b) =
      Fibonacci.S (weight a) (weight b) :=
  congrFun (congrFun Fibonacci.Reverse.sMatrix_eq (weight a)) (weight b)

end CatLib.WZW.F4LevelOne
end
