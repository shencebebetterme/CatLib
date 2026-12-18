/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:19:03 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Translation
public import CatLib.Modular.HigherGaussSum

/-! # Fermion orbit labels, block factorization and odd Gauss sums -/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Sector
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
  [Fintype (SimpleClass C)] {r : RibbonStructure C}
local notation "L" => SimpleClass C
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "t" => twistScalar ℂ r
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "D" => ∑ a : L, d a ^ 2

variable (B : Sector r)

/-- Take the smaller of the two labels in an arbitrary numbering. -/
def chosen (i : L) : Prop :=
  Fintype.equivFin L i < Fintype.equivFin L (B.flip i)

abbrev Label := { i : L // B.chosen i }

theorem complementary (i : L) : B.chosen (B.flip i) ↔ ¬ B.chosen i := by
  unfold chosen
  rw [B.twice, not_lt]
  exact lt_iff_le_and_ne.trans (and_iff_left ((Fintype.equivFin L).injective.ne (B.free i)))

theorem distinct (i j : B.Label) : B.flip i.val ≠ j.val := by
  intro e
  exact (B.complementary i.val).mp (e.symm ▸ j.property) i.property

/-- Label the simples by an orbit and a parity bit. -/
def labels : B.Label × Bool ≃ L where
  toFun x := if x.2 then B.flip x.1.val else x.1.val
  invFun i := if h : B.chosen i then (⟨i,h⟩, false)
    else (⟨B.flip i,(B.complementary i).mpr h⟩, true)
  left_inv := by
    rintro ⟨i, _ | _⟩
    · simp [i.property]
    · simp [B.complementary, i.property, B.twice]
  right_inv := by
    intro i
    by_cases h : B.chosen i <;> simp [h, B.twice]

theorem pairs (g : L → ℂ) :
    ∑ i : L, g i = ∑ a : B.Label, (g a.val + g (B.flip a.val)) := by
  rw [← Equiv.sum_comp B.labels g, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => by rw [Fintype.sum_bool, add_comm]; rfl

theorem doubled (g : L → ℂ) (h : ∀ i, g (B.flip i) = g i) :
    ∑ i : L, g i = 2 * ∑ a : B.Label, g a.val := by
  rw [B.pairs, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [h, two_mul]

theorem blocks (i j : B.Label) (a b : Bool) :
    S (B.labels (i,a)) (B.labels (j,b)) = S i.val j.val := by
  cases a <;> cases b <;> simp [labels, B.left, B.right]

theorem twists (i : B.Label) (a : Bool) :
    t (B.labels (i,a)) = t i.val * (if a then -1 else 1) := by
  cases a <;> simp [labels, B.twist]

include B in
theorem odd_gauss {n : ℕ} (h : Odd n) : higherGaussSum r n = 0 := by
  unfold higherGaussSum
  rw [B.pairs]
  exact Finset.sum_eq_zero fun a _ => by rw [B.twist, B.dimension, h.neg_pow]; ring

end CatLib.Fermionic.Sector
