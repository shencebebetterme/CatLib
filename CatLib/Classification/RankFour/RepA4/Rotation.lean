/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:11:12 +08:00
-/
module

public import CatLib.Algebra.BoolSign
public import CatLib.Classification.Modular.Pointed.Models

/-! # Triality on the two pointed categories underlying the A₄ fusion rule

The cyclic action is given on degrees by a three-cycle. It preserves the
trivial quadratic form and the form of the three-fermion plane.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open CategoryTheory MonoidalCategory LowRankPointed PointedBraiding AbelianThreeCocycle
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

abbrev Three := Cyclic 3

theorem card_three : Fintype.card Three = 3 := by
  rw [← Nat.card_eq_fintype_card]
  exact Shape.cyclicThree.card

/-- The positively ordered orbit of `x` is `x, y, z`. -/
def rotate : Three →* MulAut Klein where
  toFun g := Shape.kleinFour.aut (show Fin 6 from match g.toAdd.val with
    | 0 => 0
    | 1 => 3
    | _ => 4)
  map_one' := by
    ext a
    exact (show ∀ a : Klein,
      Shape.kleinFour.aut (0 : Fin 6) a = a by decide +kernel) a
  map_mul' := by
    intro g h
    ext a
    revert g h a
    decide +kernel

theorem rotate_free : ∀ (g : Three) (a : Klein), a ≠ 1 → rotate g a = a → g = 1 := by
  decide +kernel

theorem rotate_orbit : ∀ a : Klein, a ≠ 1 → ∃ g, rotate g Klein.x = a := by decide +kernel

/-- The two cocycles are the ordinary graded braiding and the three-fermion braiding. -/
def cocycle : Bool → cocycles Klein ℂˣ
  | false => 1
  | true => Label.threeFermion.cocycle

theorem spin_sq (b : Bool) : BoolSign.sign b ^ 2 = 1 := by cases b <;> simp [BoolSign.sign]

theorem spin_injective : Function.Injective BoolSign.sign := by
  intro b c h
  have t := congrArg Units.val h
  cases b <;> cases c <;> first | rfl | norm_num [BoolSign.sign] at t

private theorem root_two : root (2 : ZMod 4) = -1 := by
  have h : root (2 : ZMod 4) ^ 2 = 1 := by
    rw [← root_nsmul,show 2 • (2 : ZMod 4) = 0 by decide +kernel,root_zero]
  apply Units.ext
  rcases sq_eq_one_iff.mp (show ((root (2 : ZMod 4) : ℂ) ^ 2) = 1 by
    rw [← Units.val_pow_eq_pow_val,h]; rfl) with e|e
  · exact False.elim ((by decide : (2 : ZMod 4) ≠ 0)
      (root_injective ((Units.ext e).trans root_zero.symm)))
  · exact e

theorem diagonal (b : Bool) (a : Klein) :
    (cocycle b).val.2 a a = if a = 1 then 1 else BoolSign.sign b := by
  cases b
  · split <;> rfl
  · change Label.threeFermion.cocycle.val.2 a a = _
    rw [Label.cocycle_self]
    change root ((Label.threeFermion.1.representative ⟨Label.threeFermion.2,0⟩).q a) = _
    have h : ∀ x : Klein,
        (Label.threeFermion.1.representative ⟨Label.threeFermion.2,0⟩).q x =
          if x = 1 then (0 : ZMod 4) else 2 := by decide +kernel
    rw [h a]
    split
    · exact root_zero
    · exact root_two

/-- The category before taking cyclic equivariant objects. -/
abbrev Plane (b : Bool) := RibbonModel (cocycle b)
abbrev line (b : Bool) : Klein → Plane b := RibbonModel.line (cocycle b)

theorem lines (b : Bool) : TensorCategory.IsGroupOfSimples (line b) :=
  line_groupOfSimples (cocycle b)

theorem self (b : Bool) (a : Klein) :
    (β_ (line b a) (line b a)).hom =
      (Units.val (if a = 1 then (1 : ℂˣ) else BoolSign.sign b)) • 𝟙 _ := by
  rw [← diagonal]
  exact self_line _ a

end CatLib.RankFour.RepA4
