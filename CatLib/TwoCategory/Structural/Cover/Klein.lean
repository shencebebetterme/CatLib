/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:22:52 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Cover.Block
public import CatLib.TwoCategory.Pointed.Pattern
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The nonsplit cover of the binary cup product

The original Klein four twist admits no full subgroup trivialization.
In contrast, it admits a finite cover of order 2048 with elementary
abelian kernel of order 512. The diagonal object of the associated
stabilizer block has 512 simple classes in its underlying category.
No enumeration of the covering group is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Structural
open Pointed
open scoped Classical

namespace Twist
variable {G A : Type*} [Group G] [CommGroup A] (D : Twist G A)

/-- The free parameters in the kernel are precisely the entries away
from the two axes. -/
def parameters :
    D.projection.ker ≃ ({x : G // x ≠ 1} → {y : G // y ≠ 1} → A) where
  toFun a x y := a.val.entry x y
  invFun f := ⟨⟨1, fun x y =>
    if hx : x ≠ 1 then if hy : y ≠ 1 then f ⟨x,hx⟩ ⟨y,hy⟩ else 1 else 1,
    by simp, by simp⟩, rfl⟩
  left_inv a := by
    apply Subtype.ext
    apply Cover.ext
    · exact (show a.val.degree = 1 from a.property).symm
    funext x y
    by_cases hx : x = 1 <;> by_cases hy : y = 1 <;> simp [hx, hy, a.val.row, a.val.col]
  right_inv f := by
    funext x y
    simp [x.property, y.property]

theorem kernel_size [Finite G] :
    Nat.card D.projection.ker =
      (Nat.card A ^ Nat.card {y : G // y ≠ 1}) ^ Nat.card {x : G // x ≠ 1} := by
  rw [Nat.card_congr D.parameters, Nat.card_fun, Nat.card_fun]

end Twist

namespace BinaryCover
open Binary

/-- The smallest coefficient group needed for the sign twist. -/
abbrev Signs := ↥(rootsOfUnity 2 ℂ)

def data : Twist Klein Signs where
  value a b c d := ⟨twist ℂ a b c d, by
    change (twist ℂ a b c d)^2 = 1
    simp only [cup, twist, pow_two]
    exact sign_mul_self _ _⟩
  law a b c d e := Subtype.ext (cocycle ℂ a b c d e)
  norm := ⟨fun a b c => Subtype.ext ((normalized ℂ).one_left a b c),
    fun a b c => Subtype.ext ((normalized ℂ).one_second a b c),
    fun a b c => Subtype.ext ((normalized ℂ).one_third a b c),
    fun a b c => Subtype.ext ((normalized ℂ).one_right a b c)⟩

def cover : Resolution (twist ℂ) where
  E := data.Cover
  p := data.projection
  onto := data.onto
  kernel_comm := data.kernel_comm
  j a b c := data.primitive a b c
  boundary a b c d := congrArg Subtype.val (data.boundary a b c d)

theorem ker_size : Nat.card cover.p.ker = 512 := by
  change Nat.card data.projection.ker = _
  have h : Nat.card {a : Klein // a ≠ 1} = 3 := by rw [Nat.card_eq_fintype_card]; decide
  have e : Nat.card Signs = 2 := (IsPrimitiveRoot.neg_one (R := ℂ) 0 (by decide)).card_rootsOfUnity
  rw [data.kernel_size, h, e]
  decide

theorem order : Nat.card cover.E = 2048 := by
  rw [← Subgroup.card_ker_mul_card_of_surjective cover.onto, ker_size,
    show Nat.card Klein = 4 by rw [Nat.card_eq_fintype_card]; decide]

theorem nonsplit (s : Klein →* cover.E) : ¬ Function.RightInverse s cover.p :=
  cover.nonsplit (cocycle ℂ) (twist_nontrivial ℂ) s

theorem fibre_rank (g : Klein) : cover.graded.rank g = 512 :=
  (cover.rank_fibre g).trans ker_size

theorem diagonal_rank : Nat.card (SimpleClass cover.base) = 512 :=
  (Nat.card_congr cover.labels.symm).trans ker_size

end BinaryCover
end CatLib.TwoCategory.Structural
