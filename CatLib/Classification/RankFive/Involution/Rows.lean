/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:31:51 +08:00
-/
module

public import CatLib.Classification.RankFive.Involution.Products
public import CatLib.FusionCategory.Codegree.CharacterRank
public import Mathlib.Data.ZMod.Basic

/-!
# Character rows of a mixed involution

The value of a character at the invertible is a sign. Its negative
sector satisfies a quadratic identity for the formal codegree. In
particular no nonnegative integral multiple of a negative-sector
codegree is six. This gives the arithmetic obstruction to a cubic
dimension field in S. Palcoux, *Grothendieck rings of complex fusion
categories: rank 5*, hexagon:2611.00986v3, §10, pp. 18–19.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.InvolutionOrbit
open CategoryTheory MonoidalCategory CharacterProjector InducedUnit
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (o : InvolutionOrbit C)
local notation "R" => (GrothendieckRing C →+* ℂ)

/-- Character values in the involution numbering. -/
abbrev entry (χ : R) (i : Fin 5) : ℂ := χ (GrothendieckRing.of (o.label i).rep)

/-- Positive sector, where the invertible has trivial image. -/
def Positive (χ : R) : Prop := o.entry χ 1 = 1

omit [Fintype (SimpleClass C)] in
theorem entry_unit (χ : R) : o.entry χ 0 = 1 := by
  simp [entry,o.unit,GrothendieckRing.of_iso (fusionUnitClassRepIso ℂ)]

theorem entry_act (χ : R) (i : Fin 5) : o.entry χ (act i) = o.entry χ 1 * o.entry χ i := by
  rw [entry,← GrothendieckRing.of_iso (o.point_action i).some,
    GrothendieckRing.of_tensor,map_mul]

theorem entry_negative {χ : R} (h : ¬ o.Positive χ) : o.entry χ 1 = -1 := by
  have q : 1 = o.entry χ 1 * o.entry χ 1 := (o.entry_unit χ).symm.trans (o.entry_act χ 1)
  exact (eq_or_eq_neg_of_sq_eq_sq _ _ (show (o.entry χ 1)^2 = 1^2 by rw [sq,q.symm,one_pow])).resolve_left h

theorem entry_pair {χ : R} (h : o.Positive χ) : o.entry χ 4 = o.entry χ 3 :=
  (o.entry_act χ 3).trans (by rw [show o.entry χ 1 = 1 from h,one_mul])

theorem entry_neg_pair {χ : R} (h : ¬ o.Positive χ) : o.entry χ 4 = -o.entry χ 3 :=
  (o.entry_act χ 3).trans (by rw [o.entry_negative h,neg_one_mul])

theorem entry_neg_fixed {χ : R} (h : ¬ o.Positive χ) : o.entry χ 2 = 0 := by
  have q : o.entry χ 2 = o.entry χ 1 * o.entry χ 2 := o.entry_act χ 2
  rw [o.entry_negative h] at q
  linear_combination q / 2

theorem entry_mul (χ : R) (i j : Fin 5) :
    o.entry χ i * o.entry χ j =
      ∑ k, (o.parameters.table i j k : ℂ) * o.entry χ k := by
  rw [← o.eq_table]
  simpa [entry,map_sum,zsmul_eq_mul] using
    congrArg χ (categoryTable_grothendieck_mul ℂ o.label i j)

theorem positive_products {χ : R} (h : o.Positive χ) :
    o.parameters.Products (o.entry χ 3) (o.entry χ 2) :=
  o.parameters.products_of_row (o.entry_mul χ) (o.entry_unit χ) h

theorem row_codegree (χ : R) :
    dualCodegree χ = ∑ i, o.entry χ i * o.entry χ (dual o.parameters.dualSwap i) := by
  rw [dualCodegree,← Equiv.sum_comp o.label]
  simp only [entry,o.dual_label,GrothendieckRing.of_iso (fusionDualClassRepIso ℂ _)]

theorem positive_codegree {χ : R} (h : o.Positive χ) :
    dualCodegree χ = 2 + 2 * o.entry χ 3 ^ 2 + o.entry χ 2 ^ 2 := by
  rw [o.row_codegree]
  cases q : o.parameters.dualSwap <;>
    simp [dual,Fin.sum_univ_five,o.entry_unit,o.entry_pair h,show o.entry χ 1 = 1 from h] <;> ring

theorem negative_codegree {χ : R} (h : ¬ o.Positive χ) :
    (dualCodegree χ - 4) ^ 2 =
      2 * (o.parameters.t : ℂ) ^ 2 * (dualCodegree χ - 2) := by
  have q := o.entry_mul χ 3 3
  rw [o.row_codegree]
  cases s : o.parameters.dualSwap
  · simp [dual,Fin.sum_univ_five,o.entry_unit,o.entry_neg_pair h,o.entry_negative h,
      o.entry_neg_fixed h,Parameters.table,Parameters.t,s] at q ⊢
    linear_combination
      4 * (o.entry χ 3 ^ 2 - 1 +
        ((o.parameters.a : ℂ) - o.parameters.b) * o.entry χ 3) * q
  · have ab := o.parameters.symmetric s
    simp [dual,Fin.sum_univ_five,o.entry_unit,o.entry_neg_pair h,o.entry_negative h,
      o.entry_neg_fixed h,Parameters.table,Parameters.t,s,ab] at q ⊢
    have e : o.entry χ 3 ^ 2 = -1 := by linear_combination q
    ring_nf
    simp [e]

/-- Multiplying a negative-sector codegree by an integer never gives six.
The quadratic identity after clearing denominators is impossible modulo two. -/
theorem six_ne_negative {χ : R} (h : ¬ o.Positive χ) (a : ℕ) :
    (6 : ℂ) ≠ a * dualCodegree χ := by
  intro q
  let b := o.parameters.t
  have p : ((3 : ℂ) - 2 * a)^2 = (b : ℂ)^2 * (3*a - (a : ℂ)^2) := by
    have r : (dualCodegree χ - 4) ^ 2 = 2 * (b : ℂ) ^ 2 * (dualCodegree χ - 2) :=
      o.negative_codegree h
    linear_combination
      (a : ℂ)^2 / 4 * r +
      ((6 + (a : ℂ) * dualCodegree χ - 8*a) / 4 - a*(b:ℂ)^2/2) * q
  have z : ((3 : ℤ) - 2 * a)^2 = b^2 * (3*a - (a : ℤ)^2) := by exact_mod_cast p
  have v := congrArg (Int.castRingHom (ZMod 2)) z
  simp only [map_sub,map_pow,map_mul,map_ofNat,Int.coe_castRingHom,Int.cast_natCast] at v
  exact (by decide : ∀ x y : ZMod 2, (3 - 2*x)^2 ≠ y^2 * (3*x - x^2)) _ _ v

end CatLib.RankFive.InvolutionOrbit
