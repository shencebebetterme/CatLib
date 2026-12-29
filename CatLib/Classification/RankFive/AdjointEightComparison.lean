/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:18:34 +08:00
-/
module

public import CatLib.Classification.RankFive.ExchangeTwist
public import CatLib.Classification.RankFive.NonintegralDegenerate

/-! # Braided comparison for the even part of SU(2) at level eight

The square of label two is the unique square containing all simples.
The twist on that label is consequently intrinsic. The transparent
quotient identifies it with the common generator twist on the two
exchanged Fibonacci factors, giving the converse to twist invariance.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.AdjointEight
open CategoryTheory MonoidalCategory FusionCenter FusionTable Deequivariantization
open TensorCategory Fibonacci
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1350000
attribute [local instance] Abelian.hasFiniteBiproducts

local notation "R" => table Model.adjointSU2Level8
local notation "G" => Multiplicative (ZMod 2)

private theorem two : Fintype.card G = 2 := by simp

variable {A B : Type*} [Category* A] [Category* B] [FusionCategory ℂ A]
    [FusionCategory ℂ B] {e : Fin 5 ≃ SimpleClass A} (h : categoryTable ℂ e = R)
    {f : Fin 5 ≃ SimpleClass B} (g : categoryTable ℂ f = R)

include h in
theorem unique_pivot : Subsingleton (PivotalStructure A) := by
  apply subsingleton_pivotal_of_full_square ℂ (e 2)
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < categoryTable ℂ e 2 2 j by
      rw [h]
      exact (by decide : ∀ j, 0 < R 2 2 j) j)

include h g in
/-- Label two is preserved even by a tensor equivalence with no specified braiding. -/
theorem map_fixed (E : A ≌ B) [E.functor.Additive] [E.functor.Linear ℂ] [E.functor.Monoidal] :
    SimpleClass.mapEquivalence E.functor (e 2) = f 2 := by
  let v := e.trans (SimpleClass.equivOfEquivalence E)
  have r : categoryTable ℂ v = R := (categoryTable_of_equivalence E e).trans h
  obtain ⟨i,p⟩ := f.surjective (v 2)
  have all (j : Fin 5) : 0 < R i i j := by
    obtain ⟨k,hk⟩ := v.surjective (f j)
    rw [← g]
    change 0 < fusionMultiplicity ℂ (f i).rep (f i).rep (f j).rep
    rw [p,← hk]
    change 0 < categoryTable ℂ v 2 2 k
    rw [r]
    exact (by decide : ∀ k, 0 < R 2 2 k) k
  have eq := (by decide : ∀ i, (∀ j, 0 < R i i j) → i = 2) i all
  subst i
  exact p.symm

variable [BraidedCategory A] [BraidedCategory B] (r : RibbonStructure A) (s : RibbonStructure B)

/-- The twist on the full square is the common generator twist of a
Fibonacci square whose order-two equivariantization recovers the category. -/
def Exchange (A : Type*) [Category* A] [FusionCategory ℂ A] [BraidedCategory A] (z : ℂ) : Prop :=
  ∃ (D : Type 1) (_ : CategoryTheory.Category.{0} D) (_ : BraidedFusionCategory ℂ D)
    (_ : Fintype (SimpleClass D)) (P : SquareFactors D) (t : RibbonStructure D)
    (_ : CategoricalGroupAction G D) (_ : TensorGroupAction ℂ G D)
    (_ : IsBraidedGroupAction G D) (_ : LinearBraidedEquivalence ℂ A (EquivariantObject G D)),
    twistScalar ℂ t (P.index 1) = z ∧ twistScalar ℂ t (P.index 2) = z

include h in
theorem exchange : Exchange A (twistScalar ℂ r (e 2)) := by
  let := BraidedFusionCategory.ofExisting ℂ A
  obtain ⟨C,c,b,⟨J⟩⟩ := BraidedFusionCategory.exists_standard_model ℂ A
  let := SimpleClass.fintype ℂ C
  let v := e.trans (SimpleClass.equivOfEquivalence J.symm.equiv)
  have u : categoryTable ℂ v = R := (categoryTable_of_equivalence J.symm.equiv e).trans h
  have rep : Relabels (categoryRule ℂ C) R := u ▸ (categoryTable_relabels ℂ v).symm
  obtain ⟨rank,deg,ni⟩ := adjointEight_iff.mp rep
  rw [Nat.card_eq_fintype_card] at rank
  obtain ⟨m⟩ := mixed_of_nonintegral rank deg ni
  obtain ⟨F,br,a,l,full,faith,tr,_,_,fib⟩ :=
    m.fibonacci_quotient ni G (by rw [Nat.card_eq_fintype_card,two])
  let := braidedFusion F tr
  let := quotientBraided F tr
  let := SimpleClass.fintype ℂ (Modules F)
  obtain ⟨P⟩ := SquareFactors.of_model fib
  obtain ⟨t⟩ := P.ribbon
  obtain ⟨act,ten,bact,E,lin,ber,_⟩ := recovered F tr
  let U : LinearBraidedEquivalence ℂ C (EquivariantObject G (Modules F)) :=
    { equiv := E, braided := ber, additive := Functor.additive_of_preserves_binary_products E.functor,
      linear := lin }
  let V := J.symm.trans U
  let := unique_pivot h
  have five := (Nat.card_congr e.symm).trans (Nat.card_fin 5)
  have dim : fusionFPDim ℂ (e 2).rep = 2 * φ := by
    let := SimpleClass.fintype ℂ A
    rw [← categoryTable_fpDim ℂ e,h,GoldenOrbit.fixed_dimension]
  have eq := P.exchange_twist V two five t r (e 2) dim
  exact ⟨Modules F,inferInstance,inferInstance,inferInstance,P,t,act,ten,bact,V,eq,
    (P.twists_of_rank_five V two five t).symm.trans eq⟩

include h in
/-- Primitivity follows in every realization, including non-unitary ones. -/
theorem primitive : IsPrimitiveRoot (twistScalar ℂ r (e 2)) 5 := by
  obtain ⟨D,c,b,t,P,u,_,_,_,_,a,_⟩ := exchange h r
  rw [← a]
  exact P.primitive u 1 (.inl rfl)

include h g in
theorem braided_iff :
    IsBraidedEquivalent ℂ A B ↔ twistScalar ℂ r (e 2) = twistScalar ℂ s (f 2) := by
  constructor
  · intro eq
    obtain ⟨E,br,ad,lin⟩ := (isBraidedEquivalent_iff ℂ A B).mp eq
    let := unique_pivot h
    rw [← map_fixed h g E]
    exact (twistScalar_map_equivalence r s E (r.map_of_unique_pivot s E.functor) _).symm
  intro eq
  obtain ⟨C,c,b,t,P,u,act,ten,bact,F,p₁,p₂⟩ := exchange h r
  obtain ⟨D,d,b',t',Q,v,act',ten',bact',J,q₁,q₂⟩ := exchange g s
  have comp : IsBraidedEquivalent ℂ C D := by
    apply (P.braided_iff Q u v).mpr
    simp only [SquareFactors.twists,Sym2.eq_iff,Subtype.mk.injEq]
    exact .inl ⟨p₁.trans (eq.trans q₁.symm),p₂.trans (eq.trans q₂.symm)⟩
  obtain ⟨E⟩ := (isBraidedEquivalent_iff_nonempty ℂ C D).mp comp
  exact (isBraidedEquivalent_iff_nonempty ℂ A B).mpr
    (P.compare_exchange F two ((Nat.card_congr e.symm).trans (Nat.card_fin _))
      J ((Nat.card_congr f.symm).trans (Nat.card_fin _)) E)

include h g in
theorem ribbon_iff :
    IsRibbonEquivalent ℂ r.θ s.θ ↔ twistScalar ℂ r (e 2) = twistScalar ℂ s (f 2) := by
  let := unique_pivot h
  exact (r.ribbon_iff_braided_of_unique_pivot ℂ s).trans (braided_iff h g r s)

end CatLib.RankFive.AdjointEight
