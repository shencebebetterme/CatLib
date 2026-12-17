/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.RecouplingTable
public import CatLib.FusionRing.RankThree.Tables
public import CatLib.FusionCategory.FusionChannels.Duality
public import Mathlib.NumberTheory.Zsqrtd.ToReal

/-! # An orthogonal recoupling for the S₃ representation ring

The labels are the trivial, sign and plane representations. In an orthonormal
basis of the plane the projections of its tensor square are the dot product,
oriented area, and the two traceless symmetric coordinates, divided by √2.
Left and right fusion trees give the two real orthonormal bases below.
The numerator of each change-of-basis entry belongs to ℤ[√2], with common
denominator two.
-/

@[expose] public section
namespace CatLib.RepS3.Orthogonal
open CatLib CategoryTheory

def allows (a b c : Fin 3) : Bool :=
  if a = 0 then b == c else if b = 0 then a == c else
    if a = 1 ∧ b = 1 then c == 0 else if a = 2 ∧ b = 2 then true else c == 2

def channels : FusionChannels (Fin 3) where
  unit := 0
  allows := allows
  unit_left := by decide
  unit_right := by decide

def block : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℕ
  | 1, 1, 1, 1 => ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]
  | 1, 1, 2, 2 => ![![0, 0, 2], ![0, 0, 0], ![0, 0, 0]]
  | 1, 2, 1, 2 => ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]]
  | 1, 2, 2, 0 => ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]]
  | 1, 2, 2, 1 => ![![0, 0, 0], ![0, 0, 0], ![2, 0, 0]]
  | 1, 2, 2, 2 => ![![0, 0, 0], ![0, 0, 0], ![0, 0, 2]]
  | 2, 1, 1, 2 => ![![0, 0, 0], ![0, 0, 0], ![2, 0, 0]]
  | 2, 1, 2, 0 => ![![0, 0, 0], ![0, 0, 0], ![0, 0, 2]]
  | 2, 1, 2, 1 => ![![0, 0, 0], ![0, 0, 0], ![0, 0, 2]]
  | 2, 1, 2, 2 => ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]]
  | 2, 2, 1, 0 => ![![0, 0, 0], ![0, 0, 2], ![0, 0, 0]]
  | 2, 2, 1, 1 => ![![0, 0, 1], ![0, 0, 0], ![0, 0, 0]]
  | 2, 2, 1, 2 => ![![0, 0, 0], ![0, 0, 0], ![0, 0, 2]]
  | 2, 2, 2, 0 => ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]]
  | 2, 2, 2, 1 => ![![0, 0, 0], ![0, 0, 0], ![0, 0, 2]]
  | 2, 2, 2, 2 => ![![3, 3, 5], ![4, 4, 5], ![5, 6, 0]]
  | _, _, _, _ => fun _ _ => 0

def paths (a b c t x y : Fin 3) : Bool :=
  allows a b x && allows x c t && allows b c y && allows a y t

def numerator (a b c t x y : Fin 3) : Zsqrtd 2 :=
  if a = 0 ∨ b = 0 ∨ c = 0 then if paths a b c t x y then 2 else 0
  else match block a b c t x y with
    | 1 => 2
    | 2 => -2
    | 3 => 1
    | 4 => -1
    | 5 => ⟨0,1⟩
    | 6 => ⟨0,-1⟩
    | _ => 0

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem supportInt : ∀ a b c t x y, paths a b c t x y = false → numerator a b c t x y = 0 := by decide +kernel
private theorem triangleInt : ∀ a b d, allows a b d → numerator a 0 b d a b = 2 := by decide +kernel

private theorem rowsInt : ∀ a b c t x y,
    ∑ z, numerator a b c t x z * numerator a b c t y z =
      if x = y ∧ (allows a b x && allows x c t) then 4 else 0 := by decide +kernel

private theorem columnsInt : ∀ a b c t x y,
    ∑ z, numerator a b c t z x * numerator a b c t z y =
      if x = y ∧ (allows b c x && allows a x t) then 4 else 0 := by decide +kernel

private theorem pentagonInt : ∀ a b c d e x p z t,
    ∑ y, numerator a b c p x y * numerator a y d e p t * numerator b c d t y z =
      2 * (numerator x c d e p z * numerator a b z e x t) := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

noncomputable section

def embedding : Zsqrtd 2 →+* ℂ := Complex.ofRealHom.comp (Zsqrtd.toReal (d := 2) (by decide))

def symbol (a b c t x y : Fin 3) : ℂ := embedding (numerator a b c t x y) / 2

theorem symbol_real (a b c t x y : Fin 3) : star (symbol a b c t x y) = symbol a b c t x y := by
  simp [symbol, embedding]

private theorem sum_half_mul (f g : Fin 3 → Zsqrtd 2) :
    ∑ i, (embedding (f i) / 2) * (embedding (g i) / 2) = embedding (∑ i, f i * g i) / 4 := by
  rw [map_sum, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [map_mul]
  ring

def recoupling : channels.Recoupling ℂ where
  F := symbol
  supported a b c t x y h := by
    by_contra hn
    have hz := supportInt a b c t x y (Bool.eq_false_iff.mpr hn)
    exact h (by simp [symbol, hz])
  rows a b c t x y := by
    simp only [symbol, sum_half_mul, rowsInt, channels]
    split <;> simp_all [embedding,Zsqrtd.toReal_apply]
    grind
  columns a b c t x y := by
    simp only [symbol, sum_half_mul, columnsInt, channels]
    split <;> simp_all [embedding,Zsqrtd.toReal_apply]
    grind
  triangle a b d h := by
    change embedding (numerator a 0 b d a b) / 2 = 1
    rw [triangleInt _ _ _ h]
    norm_num [embedding,Zsqrtd.toReal_apply]
  pentagon a b c d e x p z t := by
    have h := congrArg embedding (pentagonInt a b c d e x p z t)
    simp only [Fin.sum_univ_three, map_add, map_mul, map_ofNat] at h
    simp only [symbol, Fin.sum_univ_three]
    linear_combination h / 8

abbrev Category := recoupling.Space

instance : RigidCategory Category := by
  apply recoupling.rigid (by decide)
  intro a
  have h : ∀ a, numerator a a a a 0 0 = if a = 2 then 1 else 2 := by decide
  change embedding (numerator a a a a 0 0) / 2 ≠ 0
  rw [h]
  split <;> norm_num [embedding,Zsqrtd.toReal_apply]

theorem fusionCategory : IsFusionCategory ℂ Category := inferInstance

/-- Moving the plane representation to label one recovers the paper's row. -/
theorem category_table :
    categoryTable (C := Category) ℂ ((Equiv.swap 1 2).trans (GradedVec.simpleClassEquiv ℂ)) =
      RankThree.selfDualTable 1 0 1 0 := by
  rw [recoupling_categoryTable recoupling (Equiv.swap 1 2)]
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

end
end CatLib.RepS3.Orthogonal
