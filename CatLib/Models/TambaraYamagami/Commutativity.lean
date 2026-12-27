/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:40:05 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Channels
public import CatLib.FusionCategory.FusionMultiplicity.RowIndependence

/-! # Why the group of a Tambara–Yamagami category is abelian

The fusion rules alone are associative for any group. A categorical
associator forces commutativity. The one-`m` pentagon makes the row
`y ↦ F(a,m,y;m)` multiplicative in `a`, and the three-`m` pentagon
identifies it with a rescaled inverse row of the associator on `m,m,m`.
Invertibility separates the rows, so these characters distinguish elements.

See Tambara and Yamagami, *Tensor Categories with Fusion Rules of Self-Duality
for Finite Abelian Groups*, J. Algebra 209 (1998), 692–707.
-/

@[expose] public section

universe z
noncomputable section
namespace CatLib.TambaraYamagami
open Label
local notation "m" => Label.duality
local notation "g" => Label.grp

variable {A k : Type z} [AddGroup A] [Fintype A] [DecidableEq A] [Field k]
    (D : (rules A).Associativity k)

/-- The unique matrix entry on `(a ⊗ m) ⊗ b → a ⊗ (m ⊗ b)` is a unit. -/
def associatorPairing (a b : A) : kˣ :=
  Units.mk0 (D.symbol (g a) m (g b) m m m)
    (D.symbol_ne_zero_of_unique (by simp) (by simp) (by intro z; cases z <;> simp))

private theorem group_group_duality_ne_zero (a b : A) :
    D.symbol (g a) (g b) m m (g (a + b)) m ≠ 0 :=
  D.symbol_ne_zero_of_unique (by simp) (by simp) (by intro z; cases z <;> simp)

/-- The pentagon on `(a,b,m,c)` gives `χ(a+b,c) = χ(a,c) χ(b,c)`. -/
theorem associatorPairing_add_left (a b c : A) :
    associatorPairing D (a + b) c = associatorPairing D a c * associatorPairing D b c := by
  have h := D.symbol_pentagon_single (g a) (g b) m (g c) m (g (a+b)) m m m m
    (by simp) (by simp) (by simp) (by intro z; cases z <;> simp)
  apply Units.ext
  apply mul_right_cancel₀ (group_group_duality_ne_zero D a b)
  rw [Units.val_mul]
  exact h.symm.trans (by simp only [associatorPairing, Units.val_mk0]; ac_rfl)

/-- The pentagon on `(a,m,b,c)` gives `χ(a,b+c) = χ(a,b) χ(a,c)`. -/
theorem associatorPairing_add_right (a b c : A) :
    associatorPairing D a (b + c) = associatorPairing D a b * associatorPairing D a c := by
  have h := D.symbol_pentagon_single (g a) m (g b) (g c) m m m (g (b+c)) m m
    (by simp) (by simp) (by simp) (by intro z; cases z <;> simp)
  have hn : D.symbol m (g b) (g c) m m (g (b+c)) ≠ 0 :=
    D.symbol_ne_zero_of_unique (by simp) (by simp) (by
      intro z hz _
      cases z <;> simp at hz
      exact congrArg Label.grp hz.symm)
  apply Units.ext
  apply mul_left_cancel₀ hn
  rw [Units.val_mul]
  exact h.symm.trans (by simp only [associatorPairing, Units.val_mk0]; ac_rfl)

/-- The normalization of row `a` relative to row `0` in the three-`m` pentagon. -/
private def rowScale (a : A) : kˣ :=
  Units.mk0 (D.symbol (g a) m m (g a) m (g 0) * D.symbol (g a) (g 0) m m (g a) m)
    (mul_ne_zero (D.symbol_ne_zero_of_unique (by simp) (by simp) (by intro z; cases z <;> simp))
      (by simpa using group_group_duality_ne_zero D a 0))

/-- Writing `T[a,y] = F(m,m,m;m)[a,y]`, the pentagon gives
`T[a,y] χ(a,y) = rowScale(a) T[0,y]`. -/
private theorem row_equation (a y : A) :
    D.symbol m m m m (g a) (g y) * (associatorPairing D a y : k) =
      (rowScale D a : k) * D.symbol m m m m (g 0) (g y) :=
  (D.symbol_pentagon_single (g a) m m m m m (g a) (g y) m (g 0)
    (by simp) (by simp) (by simp) (by intro z; cases z <;> simp)).symm

/-- The pairing separates group labels. Equal characters would make distinct
rows of the invertible associator on `m ⊗ m ⊗ m` proportional. -/
theorem associatorPairing_injective : Function.Injective (associatorPairing D) := by
  intro a b hab
  apply Label.grp.inj
  apply D.eq_of_proportional_rows (a := m) (b := m) (c := m) (d := m)
    (t := (rowScale D a : k)) (by simp) (by simp) (rowScale D b).ne_zero
  intro z
  cases z with
  | grp y =>
    apply mul_right_cancel₀ (associatorPairing D a y).ne_zero
    rw [mul_assoc, row_equation, mul_assoc, hab, row_equation, mul_left_comm]
  | duality =>
    have zero (x : A) : D.symbol m m m m (g x) m = 0 := by
      by_contra hn
      simpa using (D.supported hn).2.2.1
    simp [zero]

include D in
/-- The existence of a natural invertible associator satisfying the pentagon
forces the underlying group to be abelian, even before choosing unitors. -/
theorem add_comm_of_associativity (a b : A) : a + b = b + a := by
  apply associatorPairing_injective D
  funext c
  rw [associatorPairing_add_left, associatorPairing_add_left, mul_comm]

/-- Upgrade the original group to an abelian group, preserving the operations
and the original `AddGroup` instance definitionally. -/
@[instance_reducible] def addCommGroupOfAssociativity : AddCommGroup A where
  __ := ‹AddGroup A›
  add_comm := add_comm_of_associativity D

end CatLib.TambaraYamagami
