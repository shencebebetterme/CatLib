/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:28:29 +08:00
-/
module

public import CatLib.Models.RankFive.ClassCount
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct

/-! # The two affine Frobenius groups with five conjugacy classes

In both models a cyclic translation group is acted upon by multiplication
by powers of two. The orders of two modulo five and seven are four and
three respectively. Commutativity reduces to the equality of the two
translation coordinates.
-/

@[expose] public section
namespace CatLib.RankFive

open Multiplicative

def scalarAction {p n : ℕ} (t : ZMod n → ZMod p)
    (unit : t 0 = 1) (mul : ∀ i j, t (i + j) = t i * t j) :
    Multiplicative (ZMod n) →* MulAut (Multiplicative (ZMod p)) where
  toFun i :=
    { toFun := fun x => ofAdd (t i.toAdd * x.toAdd)
      invFun := fun x => ofAdd (t (-i.toAdd) * x.toAdd)
      left_inv := by
        intro x
        change ofAdd (t (-i.toAdd) * (t i.toAdd * x.toAdd)) = x
        rw [← mul_assoc,← mul,neg_add_cancel,unit,one_mul]
        rfl
      right_inv := by
        intro x
        change ofAdd (t i.toAdd * (t (-i.toAdd) * x.toAdd)) = x
        rw [← mul_assoc,← mul,add_neg_cancel,unit,one_mul]
        rfl
      map_mul' := fun _ _ => congrArg ofAdd (mul_add _ _ _) }
  map_one' := by
    apply MulEquiv.ext
    intro x
    change ofAdd (t 0 * x.toAdd) = x
    rw [unit,one_mul]
    rfl
  map_mul' := by
    intro i j
    apply MulEquiv.ext
    intro x
    exact congrArg ofAdd ((congrArg (· * x.toAdd) (mul i.toAdd j.toAdd)).trans
      (mul_assoc _ _ _))

private def commuting {p n : ℕ} (t : ZMod n → ZMod p)
    (z : (ZMod p × ZMod n) × (ZMod p × ZMod n)) : Prop :=
  z.1.1 + t z.1.2 * z.2.1 = z.2.1 + t z.2.2 * z.1.1

private instance {p n : ℕ} (t : ZMod n → ZMod p) : DecidablePred (commuting t) :=
  fun _ => inferInstanceAs (Decidable (_ = (_ : ZMod p)))

private theorem classes {p n : ℕ} [NeZero p] [NeZero n]
    (t : ZMod n → ZMod p) (unit : t 0 = 1) (mul : ∀ i j, t (i + j) = t i * t j)
    (count : (Finset.univ.filter (commuting t)).card = 5 * Fintype.card (ZMod p × ZMod n)) :
    Nat.card (ConjClasses (Multiplicative (ZMod p) ⋊[scalarAction t unit mul]
      Multiplicative (ZMod n))) = 5 := by
  let e : ZMod p × ZMod n ≃ Multiplicative (ZMod p) ⋊[scalarAction t unit mul]
        Multiplicative (ZMod n) :=
    { toFun := fun z => ⟨ofAdd z.1, ofAdd z.2⟩
      invFun := fun g => ⟨g.left.toAdd, g.right.toAdd⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine classNumber_of_coordinates e (commuting t) (fun x y => ?_) count
  exact ⟨fun h => SemidirectProduct.ext (congrArg ofAdd h) (congrArg ofAdd (add_comm x.2 y.2)),
    fun h => congrArg (fun z : Multiplicative (ZMod p) ⋊[scalarAction t unit mul] Multiplicative (ZMod n) => z.left.toAdd) h.eq⟩

/-- The action by powers of two on the five translations. -/
def affine20Action : Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod 5)) :=
  scalarAction (fun i => 2 ^ i.val) (by decide +kernel) (by decide +kernel)

/-- The order-three subgroup of the automorphisms of the seven translations. -/
def frobenius21Action : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 7)) :=
  scalarAction (fun i => 2 ^ i.val) (by decide +kernel) (by decide +kernel)

abbrev Affine20 := Multiplicative (ZMod 5) ⋊[affine20Action] Multiplicative (ZMod 4)
abbrev Frobenius21 := Multiplicative (ZMod 7) ⋊[frobenius21Action] Multiplicative (ZMod 3)

instance : Finite Affine20 := Finite.of_equiv _ SemidirectProduct.equivProd.symm
instance : Finite Frobenius21 := Finite.of_equiv _ SemidirectProduct.equivProd.symm

set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

theorem classNumber_affine20 : Nat.card (ConjClasses Affine20) = 5 :=
  classes (fun i : ZMod 4 => (2 : ZMod 5) ^ i.val)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem classNumber_frobenius21 : Nat.card (ConjClasses Frobenius21) = 5 :=
  classes (fun i : ZMod 3 => (2 : ZMod 7) ^ i.val)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end CatLib.RankFive
