/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:12:32 +08:00
-/
module

public import CatLib.Classification.RankFour.FibonacciSquareSwap
public import CatLib.Classification.RankFive.RankFourCondensation
public import CatLib.FusionCategory.Pointed.Braided.UnitAction
public import CatLib.TensorCategory.Equivariantization.BraidedComparison
public import CatLib.TensorCategory.Extension.LiftEquivariantization
public import CatLib.TensorCategory.Extension.UniqueLift

/-! # Recovering a rank-five equivariantization from a Fibonacci square

An order-two action giving a rank-five equivariantization moves a simple.
It must therefore exchange the Fibonacci factors. The induced action on
equivalence classes is forced, and the absence of tensor automorphisms
of the identity gives the coherent comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedAutEquivClass CategoricalGroupAction
open FusionCenter TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

variable {G A B C D : Type*} [Group G] [Fintype G] [Category* A] [Category* B]
    [Category* C] [Category* D] [FusionCategory ℂ A] [FusionCategory ℂ B]
    [FusionCategory ℂ C] [FusionCategory ℂ D]
    [BraidedCategory A] [BraidedCategory B] [BraidedCategory C] [BraidedCategory D]
    [CategoricalGroupAction G C] [TensorGroupAction ℂ G C] [IsBraidedGroupAction G C]
    [CategoricalGroupAction G D] [TensorGroupAction ℂ G D] [IsBraidedGroupAction G D]

omit [BraidedCategory A] in
/-- For an involution, a rank smaller than twice that of the input
category detects a nonidentity class at the generator. -/
theorem EquivariantObject.nontrivial_involution (e : A ≌ EquivariantObject G C)
    (two : Fintype.card G = 2) (small : Nat.card (SimpleClass A) < 2 * Nat.card (SimpleClass C))
    (g : G) (ne : g ≠ 1) : braidedClasses ℂ G C g ≠ 1 := by
  obtain ⟨h,x,moved⟩ := moved_of_rank_lt e (by omega) (by rwa [two])
  have hne : h ≠ 1 := by
    intro p
    subst h
    exact moved ⟨(oneIso G C).app _⟩
  obtain ⟨a,_,ha⟩ := (Nat.card_eq_two_iff' (1 : G)).mp (by rwa [Nat.card_eq_fintype_card])
  rw [(ha g ne).trans (ha h hne).symm]
  intro trivial
  let : (act C h).Additive := Functor.additive_of_preserves_binary_products _
  obtain ⟨u,_⟩ := (of_eq_iff (F := braidedEquivalence ℂ C h)
    (G := LinearBraidedEquivalence.refl)).mp trivial
  exact moved ⟨u.app x.rep⟩

namespace Fibonacci.SquareFactors

variable [Fintype (SimpleClass C)] (P : SquareFactors C)
    (e : LinearBraidedEquivalence ℂ A (EquivariantObject G C))
    (two : Fintype.card G = 2) (five : Nat.card (SimpleClass A) = 5)

include e two five P in
private theorem action_ne_one (g : G) (ne : g ≠ 1) : braidedClasses ℂ G C g ≠ 1 := by
  apply EquivariantObject.nontrivial_involution e.equiv two _ g ne
  rw [five,← Nat.card_congr P.index,Nat.card_fin]
  decide

include e two five in
theorem twists_of_rank_five (r : RibbonStructure C) :
    twistScalar ℂ r (P.index 1) = twistScalar ℂ r (P.index 2) := by
  obtain ⟨g,n,_⟩ := (Nat.card_eq_two_iff' (1 : G)).mp (by rwa [Nat.card_eq_fintype_card])
  let : (act C g).Additive := Functor.additive_of_preserves_binary_products _
  exact P.twists_of_swap r (braidedEquivalence ℂ C g) (P.action_ne_one e two five g n)


include P e two five in
/-- A braided comparison of the underlying squares suffices to compare
their rank-five equivariantizations. -/
theorem compare_exchange (f : LinearBraidedEquivalence ℂ B (EquivariantObject G D))
    (five' : Nat.card (SimpleClass B) = 5) (E : LinearBraidedEquivalence ℂ C D) :
    Nonempty (LinearBraidedEquivalence ℂ A B) := by
  let := P.unique_tensor_aut
  let ρ := braidedClasses ℂ G C
  have nz (g : G) (ne : g ≠ 1) : ρ g ≠ 1 := P.action_ne_one e two five g ne
  let L : Lift ρ := { represents := fun _ => rfl }
  let left : LinearBraidedEquivalence ℂ A L.Equivariant := e
  let := alongEquivalence G E.equiv
  let := tensorAlong G E.equiv ℂ
  let := braidedAlong G E
  let J := f.trans (braidedComparison G E).symm
  have same (g : G) : braidedClasses ℂ G C g = ρ g := by
    by_cases h : g = 1
    · rw [h,map_one,map_one]
    exact P.swap_unique _ _ (P.action_ne_one J two five' g h) (nz g h)
  let M : Lift ρ := { represents := same }
  let right : LinearBraidedEquivalence ℂ B M.Equivariant := J
  obtain ⟨u⟩ := Lift.equivariant_congr (M.isomorphic_of_subsingleton L)
  exact ⟨(left.trans u).trans right.symm⟩

end Fibonacci.SquareFactors
end CatLib
