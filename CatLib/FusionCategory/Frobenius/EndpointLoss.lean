/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:35:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OuterSubquotient
public import CatLib.NumberTheory.UltrametricDeterminant
import Mathlib.Tactic.Linarith

/-! # The two endpoint norms in Lemma 7.1

A uniform projection onto the entire middle tensor power costs a
single constant. The hypothetical gain on all lifts therefore gives
a linear lower bound on the loss of determinant value. This estimate
is independent of the outer filtrations and of their multiplicities.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Module
open scoped NNReal
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k]

/-- Use the same absolute value for multiplicative word norms and
real-valued determinant estimates. -/
def realAbv (v : AbsoluteValue k ℝ≥0) : AbsoluteValue k ℝ where
  toFun x := v x
  map_mul' x y := by simp
  nonneg' _ := NNReal.coe_nonneg _
  eq_zero' x := by simp
  add_le' x y := NNReal.coe_le_coe.mpr (v.add_le x y)

theorem realAbv_nonarchimedean {v : AbsoluteValue k ℝ≥0} (hv : IsNonarchimedean v) :
    IsNonarchimedean (realAbv v) := fun x y ↦ by
  change (v (x + y) : ℝ) ≤ max (v x : ℝ) (v y : ℝ)
  rw [← NNReal.coe_max]
  exact NNReal.coe_le_coe.mpr (hv x y)

namespace WordCoordinates
open ScalarLift
variable {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    {p : PivotalStructure C} {Word : C → Prop} {s : WordMoves Word} {v : AbsoluteValue k ℝ≥0}
    {P B : C} (t : WordCoordinates s p v) (q : P ⟶ B) (n : ℕ)

local notation "Xn" => actionWord (P ⊗ (Pᘁ : C)) (𝟙_ C) n
local notation "Yn" => actionWord (𝟙_ C) (𝟙_ C) n
local notation "An" => actionWord (T q) (𝟙_ C) n
local notation "ιn" => repeatMap (embed q) n
local notation "ℓn" => repeatMap (ScalarLift.scalar q) n

/-- Data at a single step of the two-filtration comparison. The target
basis measures the induced norm on the bottom piece. The source basis
measures the quotient from the top along the repeated contraction.
Only the two indicated directions of their quotient properties are used.
The weight can be taken to be the Frobenius-Perron dimension. -/
structure Endpoints (D : SimpleClass C → C) (u : ∀ j, D j ⟶ j.rep) where
  o : Outer Word
  rank : SimpleClass C → ℕ
  weight : SimpleClass C → ℝ
  nonneg : ∀ j, 0 ≤ weight j
  pos : 0 < ∑ j, weight j * rank j
  target : ∀ j : SimpleClass C, Basis (Fin (rank j)) k (j.rep ⟶ o.L ⊗ (Yn ⊗ o.R))
  source : ∀ j : SimpleClass C, Basis (Fin (rank j)) k (j.rep ⟶ o.L ⊗ (Yn ⊗ o.R))
  fixed : ∀ j : SimpleClass C, Basis (Fin (rank j)) k (j.rep ⟶ o.L ⊗ (Yn ⊗ o.R))
  restrict : ∀ (j : SimpleClass C) (x : j.rep ⟶ o.L ⊗ (Yn ⊗ o.R))
    (z : j.rep ⟶ o.S ⊗ (Yn ⊗ o.T)), z ≫ o.quot Yn = x →
    coordSupNorm (realAbv v) (target j) x ≤ t.norm.size (u j ≫ z ≫ o.incl Yn)
  attain : ∀ (j : SimpleClass C) (x : j.rep ⟶ o.L ⊗ (Yn ⊗ o.R)),
    ∃ (a : j.rep ⟶ o.L ⊗ (An ⊗ o.R)) (z : j.rep ⟶ o.S ⊗ (Xn ⊗ o.T)),
      z ≫ o.quot Xn = a ≫ o.L ◁ (ιn ▷ o.R) ∧ a ≫ o.L ◁ (ℓn ▷ o.R) = x ∧
      t.norm.size (u j ≫ z ≫ o.incl Xn) ≤ coordSupNorm (realAbv v) (source j) x

namespace Endpoints
variable {t q n} {D : SimpleClass C → C} {u : ∀ j, D j ⟶ j.rep}
    (a : t.Endpoints q n D u)

/-- Normalized determinant difference between the bottom and the top. -/
def loss : ℝ :=
  ((∑ j, a.weight j * detValue (realAbv v) (a.target j) (a.fixed j)) -
    (∑ j, a.weight j * detValue (realAbv v) (a.source j) (a.fixed j))) /
      ∑ j, a.weight j * a.rank j

theorem loss_ge (hv : IsNonarchimedean v) (hp : Word P) (hd : ∀ j, Word (D j))
    {d : ℝ≥0} (hd₀ : 0 < d) (gain : t.Gain d (embed q) (ScalarLift.scalar q))
    (r : Xn ⟶ An) (hr : ιn ≫ r = 𝟙 _) (bound : t.norm.size (r ≫ ιn) ≤ t.K ^ 18) :
    n * Real.log d - Real.log (t.K ^ 18 : ℝ≥0) ≤ a.loss := by
  let c := t.K ^ 18
  have hc : 0 < c := pow_pos (zero_lt_one.trans_le t.one_le) _
  have h := gain.contractions hp a.o.hu a.o.hv n
  have hw := actionWord_mem s (s.tensor hp (s.dual hp)) s.unit n
  have point (j : SimpleClass C) (x : j.rep ⟶ a.o.L ⊗ (Yn ⊗ a.o.R)) :
      d ^ n * coordSupNorm (realAbv v) (a.target j) x ≤
        c * coordSupNorm (realAbv v) (a.source j) x :=
    (Gain.subquotient a.o h hw (hd j) (u j) r hr x _ _ (a.restrict j x) (a.attain j x)).trans
      (mul_le_mul_left bound _)
  have hp' : 0 < (d : ℝ) := NNReal.coe_pos.mpr hd₀
  have hc' : 0 < (c : ℝ) := NNReal.coe_pos.mpr hc
  have ht := weighted_detValue_le (realAbv v) (realAbv_nonarchimedean hv)
    a.target a.source a.fixed a.weight a.nonneg (Real.log c - n * Real.log d)
    (fun j x ↦ by
      rw [Real.exp_sub, Real.exp_log hc', Real.exp_nat_mul, Real.exp_log hp',
        div_mul_eq_mul_div, le_div_iff₀' (pow_pos hp' _)]
      exact_mod_cast point j x)
  simp only [Fintype.card_fin] at ht
  rw [loss, le_div_iff₀ a.pos]
  change (↑n * Real.log d - Real.log c) * _ ≤ _
  linarith

end Endpoints
end WordCoordinates
end CatLib.Frobenius
