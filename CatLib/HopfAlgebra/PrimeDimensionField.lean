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

/-- A split product of an odd number greater than one of copies of ℚ is
never a rational group algebra. -/
theorem rationalFunctions_not_groupAlgebra {I : Type*} [Fintype I] (odd : Odd (Fintype.card I))
    (large : 1 < Fintype.card I) (G : Type*) [Group G] :
    ¬ Nonempty (MonoidAlgebra ℚ G ≃ₐ[ℚ] (I → ℚ)) := by
  rintro ⟨e⟩
  have card : Nat.card G = Fintype.card I := (finrank_eq_nat_card_basis (MonoidAlgebra.basis G ℚ)).symm.trans
    (e.toLinearEquiv.finrank_eq.trans (finrank_pi ℚ))
  have := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card G)).2
  have := (Finite.one_lt_card_iff_nontrivial (α := G)).mp (card ▸ large)
  obtain ⟨g,hg⟩ := exists_ne (1 : G)
  let f := e.toAlgHom.toMonoidHom.comp (MonoidAlgebra.of ℚ G)
  have power : g ^ Fintype.card I = 1 := card ▸ pow_card_eq_one' (x := g)
  have eq : f g = 1 := by
    funext i
    apply odd.pow_injective
    change (f g ^ Fintype.card I) i = ((1 : I → ℚ) ^ Fintype.card I) i
    rw [← map_pow,power,map_one,one_pow]
  exact hg (MonoidAlgebra.of_injective (R := ℚ) (e.injective (eq.trans f.map_one.symm)))

/-- This prime-dimensional rational Hopf algebra is not a group algebra,
even after forgetting both coalgebra structures. -/
theorem rationalCyclicFunctions_not_groupAlgebra (G : Type*) [Group G] :
    ¬ Nonempty (MonoidAlgebra ℚ G ≃ₐ[ℚ] RationalCyclicFunctions) :=
  rationalFunctions_not_groupAlgebra (I := Multiplicative (ZMod 3)) (by decide) (by decide) G

/-- The nine-dimensional rational function Hopf algebra likewise disproves
the unsplit-field wording of EGNO 9.14.10. -/
theorem rationalCyclicFunctionsNine_not_groupAlgebra (G : Type*) [Group G] :
    ¬ Nonempty (MonoidAlgebra ℚ G ≃ₐ[ℚ] (Multiplicative (ZMod 9) → ℚ)) :=
  rationalFunctions_not_groupAlgebra (I := Multiplicative (ZMod 9)) (by decide) (by decide) G

end CatLib.PrimeDimension

