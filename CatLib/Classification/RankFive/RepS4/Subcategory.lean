/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:25:54 +08:00
-/
module

public import CatLib.Classification.RankFive.RepS4.Central
public import CatLib.Classification.RankFive.RepS4.Action
public import CatLib.TensorCategory.Deequivariantization.Prime

/-! # Recognition of the transparent copy of the triangle group

The three smaller labels form a symmetric subcategory of dimension six.
The degree-two label has full square there. Diagonal support ensures both
trivial parity and a centerless reconstruction group.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.RepS4
open CategoryTheory MonoidalCategory ClosedSimpleClasses FiniteGroupRepresentations
open RankFour.RepA4 LowRankPointed Deequivariantization
open scoped Classical
attribute [local instance] ClosedSimpleClasses.fusionCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

theorem triangle_of_centerless {G : Type} [Group G] [Finite G] (card : Nat.card G = 6)
    (z : Subsingleton (Subgroup.center G)) : Nonempty (Triangle ≃* G) := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨K,k⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) 2 (n := 1) (by rw [card]; decide)
  rw [pow_one] at k
  let := isCyclic_of_prime_card k
  obtain ⟨P,n,p,prod⟩ := PrimeProduct.small_complement (by decide : Nat.Prime 3) K
    (by rw [card,k]) (by rw [k]; decide)
  have inj : Function.Injective (GeneralizedDihedral.inversion Three) := by
    have test : ∀ a b, GeneralizedDihedral.inversion Three a (Cyclic.gen 3) =
        GeneralizedDihedral.inversion Three b (Cyclic.gen 3) → a = b := by decide +kernel
    exact fun a b h => test a b (congrArg (fun f : MulAut Three => f (Cyclic.gen 3)) h)
  exact PrimeProduct.semidirect_of_centerless prod z _ inj
    (Shape.cyclicTwo.card.trans k.symm) (Shape.cyclicThree.card.trans p.symm) (by rw [p]; decide)

local notation "R" => IntegralRule.repS4
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = (R).table)

def triangle : ClosedSimpleClasses ℂ C where
  mem i := e.symm i < 3
  unit := by
    rw [← ((R).laws.simple_labels ℂ e h).1, e.symm_apply_apply]
    decide
  dual i _ := by
    obtain ⟨j,rfl⟩ := e.surjective i
    rwa [← ((R).laws.simple_labels ℂ e h).2 j,(by decide : ∀ l, RankFive.dual (R).model l = l) j]
  mul i j l hi hj pos := by
    obtain ⟨a,rfl⟩ := e.surjective i
    obtain ⟨b,rfl⟩ := e.surjective j
    obtain ⟨c,rfl⟩ := e.surjective l
    simp only [e.symm_apply_apply] at hi hj ⊢
    change categoryTable ℂ e a b c ≠ 0 at pos
    rw [h] at pos
    exact (by decide : ∀ i j l : Fin 5, i < 3 → j < 3 → (R).table i j l ≠ 0 → l < 3) a b c hi hj pos

theorem mem_triangle (i : Fin 5) : (triangle h).mem (e i) ↔ i < 3 := by
  change e.symm (e i) < 3 ↔ _
  rw [e.symm_apply_apply]

theorem transparent :
    triangle h ≤ centralizerClasses ℂ (⊤ : ObjectProperty C) := by
  intro i hi
  obtain ⟨a,rfl⟩ := e.surjective i
  have small := (mem_triangle h a).mp hi
  have cases : ∀ i : Fin 5, i < 3 → i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases cases a small with rfl | rfl | rfl
  · rw [((R).laws.simple_labels ℂ e h).1]
    exact (centralizerClasses ℂ (⊤ : ObjectProperty C)).unit
  · exact fun X _ => central_line h X
  · exact fun X _ => central_doublet h X

variable [Fintype (SimpleClass C)]

theorem mass : (triangle h).fpDim = Nat.card Triangle := by
  rw [fpDim_eq_sum, Finset.sum_filter, ← e.sum_comp,order]
  simp only [mem_triangle h, (R).dimension h]
  norm_num [Fin.sum_univ_five,IntegralRule.degrees]

omit [Fintype (SimpleClass C)] in
theorem diagonal_triangle {n : ℕ} (f : Fin n ≃ SimpleClass (triangle h).Category) :
    (categoryTable ℂ f).DiagonalSupport := by
  let S := triangle h
  let x : S.Label := ⟨e 2,(mem_triangle h 2).mpr (by decide)⟩
  intro i
  obtain ⟨j,hj⟩ := (f.trans S.simpleEquiv).surjective x
  have label : (S.simpleEquiv (f j)).1 = e 2 :=
    congrArg (fun y : S.Label => y.1) hj
  refine ⟨j,?_⟩
  change fusionMultiplicity ℂ (f i).rep (f j).rep (f j).rep ≠ 0
  rw [S.multiplicity,label]
  have a := (S.simpleEquiv (f i)).2
  obtain ⟨l,hl⟩ := e.surjective (S.simpleEquiv (f i)).1
  rw [← hl] at a ⊢
  change categoryTable ℂ e l 2 2 ≠ 0
  rw [h]
  exact (by decide : ∀ l : Fin 5, l < 3 → (R).table l 2 2 ≠ 0) _ ((mem_triangle h _).mp a)

theorem tannakian : (triangle h).Tannakian := by
  have cen : triangle h ≤ (⊤ : ClosedSimpleClasses ℂ C).centralizer := by
    rw [centralizer, property_top]
    exact transparent h
  have sym := cen.trans (centralizer_antitone (le_top : triangle h ≤ ⊤))
  apply ((triangle h).tannakian_iff sym).mpr
  let := (triangle h).inheritedSymmetry sym
  let := SimpleClass.fintype ℂ (triangle h).Category
  let f := (Fintype.equivFin (SimpleClass (triangle h).Category)).symm
  exact (diagonal_triangle h f).tannakian (e := f) rfl

theorem recognizes : Recognizes Triangle (triangle h) := by
  intro L group finite card E
  let := SimpleClass.fintype ℂ (triangle h).Category
  let f := (Fintype.equivFin (SimpleClass (triangle h).Category)).symm
  let := (diagonal_triangle h f).universal_trivial (k := ℂ) (e := f) (show categoryTable ℂ f = _ from rfl)
  obtain ⟨u⟩ := universal_of_equivalence ℂ L E.equiv
  obtain ⟨v⟩ := triangle_of_centerless (card.trans order) u.symm.injective.subsingleton
  exact ⟨v.symm⟩

end CatLib.RankFive.RepS4
