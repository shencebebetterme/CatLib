module

public import CatLib.HopfAlgebra.Functions.Basic
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Algebra.Group.TypeTags.Finite

/-! # Why a splitting field matters in EGNO 9.14.7

The rational functions on the cyclic group of order three form a
three-dimensional Hopf algebra. An odd-order element of any group maps to
the identity under every homomorphism into a product of copies of ℚˣ.
Thus this rational function algebra is not even isomorphic as an algebra
to a rational group algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.PrimeDimension
open Module MonoidAlgebra
open scoped CatLib.FiniteFunctions

/-- The function algebra on the constant group of order three. -/
abbrev RationalCyclicFunctions := Multiplicative (ZMod 3) → ℚ

example : HopfAlgebra ℚ RationalCyclicFunctions := inferInstance

theorem finrank_rationalCyclicFunctions : finrank ℚ RationalCyclicFunctions = 3 := by
  rw [finrank_pi]
  change Fintype.card (ZMod 3) = 3
  exact ZMod.card 3

/-- This prime-dimensional rational Hopf algebra is not a group algebra,
even after forgetting both coalgebra structures. -/
theorem rationalCyclicFunctions_not_groupAlgebra (G : Type*) [Group G] :
    ¬ Nonempty (MonoidAlgebra ℚ G ≃ₐ[ℚ] RationalCyclicFunctions) := by
  rintro ⟨e⟩
  have card : Nat.card G = 3 := (finrank_eq_nat_card_basis (MonoidAlgebra.basis G ℚ)).symm.trans
    (e.toLinearEquiv.finrank_eq.trans finrank_rationalCyclicFunctions)
  have := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card G)).2
  have := (Finite.one_lt_card_iff_nontrivial (α := G)).mp (by omega)
  obtain ⟨g,hg⟩ := exists_ne (1 : G)
  let f := e.toAlgHom.toMonoidHom.comp (MonoidAlgebra.of ℚ G)
  have cube : g^3 = 1 := card ▸ pow_card_eq_one' (x := g)
  have eq : f g = 1 := by
    funext i
    apply (by decide : Odd 3).pow_injective
    change (f g ^ 3) i = ((1 : RationalCyclicFunctions) ^ 3) i
    rw [← map_pow,cube,map_one,one_pow]
  exact hg (MonoidAlgebra.of_injective (R := ℚ) (e.injective (eq.trans f.map_one.symm)))

end CatLib.PrimeDimension

