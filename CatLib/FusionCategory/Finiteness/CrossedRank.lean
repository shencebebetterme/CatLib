/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 11:45:18 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.RankTransfer
public import CatLib.FusionCategory.Finiteness.TensorFunctors
public import CatLib.Models.FiniteGroupRepresentations.Fusion
public import CatLib.TensorCategory.Crossed.EquivalenceOperations
public import CatLib.TensorCategory.Crossed.GaugingCorrespondence
public import CatLib.TensorCategory.Equivariantization.Rank

/-! # Rank finiteness for braided G-crossed fusion categories

For a fixed finite group, equivariantization has rank at most |G| times the
original rank. For each possible braided category, there are only finitely
many choices of the marking Rep(G) → D up to monoidal natural isomorphism.
The gauging correspondence then gives the result with the original action,
grading and crossed braiding. The grading need not be faithful.

This is the gauging argument for the conclusion of quantum-topology R227
(4934c65), using CatLib's proof of EGNO Theorem 8.24.3.
-/

@[expose] public section
noncomputable section
namespace CatLib.Gauging
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

universe v w u z
variable {k G : Type z} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
  {I : Type u} {n : ℕ}

namespace Marked

/-- Move a marking to a fixed braided representative. -/
def transport (X Y : Marked.{v,w} k G)
    (F : LinearBraidedEquivalence k X.carrier Y.carrier) : Marked.{v,w} k G where
  carrier := Y.carrier
  inclusion := X.inclusion ⋙ F.equiv.functor

omit [IsAlgClosed k] [CharZero k] [Fintype G] in
/-- A monoidal isomorphism of the transported markings suffices. -/
theorem mk_eq_of_transport (X Y : Marked.{v,w} k G)
    (F : LinearBraidedEquivalence k X.carrier Y.carrier)
    {Z : Marked.{v,w} k G} (E : LinearBraidedEquivalence k Z.carrier Y.carrier)
    (e : X.inclusion ⋙ F.equiv.functor ≅ Z.inclusion ⋙ E.equiv.functor)
    (he : e.hom.IsMonoidal) :
    Quot.mk Marked.Equivalent X = Quot.mk Marked.Equivalent (Z.transport Y E) := by
  apply Quot.sound
  exact ⟨F.equiv.functor, inferInstance, F.braided, F.linear, e.symm,
    inferInstanceAs e.inv.IsMonoidal⟩

private theorem finite_markings (X : I → Marked.{v,w} k G) (Y : Marked.{v,w} k G)
    (F : ∀ i, LinearBraidedEquivalence k (X i).carrier Y.carrier) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, Quot.mk Marked.Equivalent (X j) = Quot.mk Marked.Equivalent (X i) := by
  let T (i) := (X i).inclusion ⋙ (F i).equiv.functor
  let a (i) : (T i).Additive := inferInstanceAs ((X i).inclusion ⋙ (F i).equiv.functor).Additive
  let m (i) : (T i).Monoidal := inferInstanceAs ((X i).inclusion ⋙ (F i).equiv.functor).Monoidal
  let l (i) : (T i).Linear k := inferInstanceAs (((X i).inclusion ⋙ (F i).equiv.functor).Linear k)
  obtain ⟨S,hS⟩ := finite_tensorFunctors k T
  refine ⟨S,fun i => ?_⟩
  obtain ⟨j,hj,e,he⟩ := hS i
  refine ⟨j,hj,?_⟩
  exact (mk_eq_of_transport (X j) Y (F j) (F j) (Iso.refl _)
    (inferInstanceAs (NatTrans.IsMonoidal (𝟙 (T j))))).trans
    (mk_eq_of_transport (X i) Y (F i) (F j) e he).symm

/-- For any family with finitely many underlying braided classes there are
only finitely many marked classes, with representatives in the family. -/
theorem finite_family_of_finite_braided (X : I → Marked.{v,w} k G)
    (h : Finite (Quotient (LinearBraidedEquivalence.familySetoid k (fun i => (X i).carrier)))) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T,
      Quot.mk Marked.Equivalent (X j) = Quot.mk Marked.Equivalent (X i) := by
  let q := Quotient.mk (LinearBraidedEquivalence.familySetoid k (fun i => (X i).carrier))
  refine finite_representatives_of_finite_range q (Set.toFinite (Set.range q)) _ ?_
  rintro _ ⟨i,rfl⟩
  let J := {j : I // q j = q i}
  have E (j : J) : Nonempty (LinearBraidedEquivalence k (X j).carrier (X i).carrier) :=
    Quotient.exact j.property
  exact finite_markings (fun j : J => X j) (X i) (fun j => (E j).some)

/-- Rank finiteness with a fixed Tannakian marking. -/
theorem finite_family_of_rank_le (X : I → Marked.{v,w} k G)
    (h : ∀ i, Nat.card (SimpleClass (X i).carrier) ≤ n) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T,
      Quot.mk Marked.Equivalent (X j) = Quot.mk Marked.Equivalent (X i) :=
  finite_family_of_finite_braided X
    (finite_braided_quotient_of_rank_le_over k (fun i => (X i).carrier) h)

end Marked

namespace Crossed

theorem rank_gauged_le (X : Crossed.{v,w} k G) :
    Nat.card (SimpleClass X.gauged.carrier) ≤ Fintype.card G * Nat.card (SimpleClass X.carrier) :=
  EquivariantObject.rank_le k G X.carrier

/-- Representatives up to crossed braided equivalence may be drawn from
the given family, including when its ranks vary. -/
theorem finite_family_of_rank_le (X : I → Crossed.{v,w} k G)
    (h : ∀ i, Nat.card (SimpleClass (X i).carrier) ≤ n) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T,
      Nonempty (CrossedBraiding.CrossedEquivalence (X j).crossing (X i).crossing) := by
  obtain ⟨T,hT⟩ := Marked.finite_family_of_rank_le (fun i => (X i).gauged)
    (n := Fintype.card G * n) fun i =>
      (X i).rank_gauged_le.trans (Nat.mul_le_mul_left _ (h i))
  refine ⟨T,fun i => ?_⟩
  obtain ⟨j,hj,e⟩ := hT i
  exact ⟨j,hj,mk_eq_iff.mp ((correspondence k G).injective e)⟩

/-- **G-crossed rank finiteness.** Only finitely many crossed braided
equivalence classes have rank bounded by n. -/
theorem finite_classes_of_rank_le (k G : Type z) [Field k] [IsAlgClosed k] [CharZero k]
    [Group G] [Fintype G] (n : ℕ) :
    {q : CrossedClasses.{v,w} k G | ∃ X : Crossed.{v,w} k G,
      Nat.card (SimpleClass X.carrier) ≤ n ∧ Quot.mk Crossed.Equivalent X = q}.Finite := by
  let J := {X : Crossed.{v,w} k G // Nat.card (SimpleClass X.carrier) ≤ n}
  obtain ⟨T,hT⟩ := finite_family_of_rank_le (fun i : J => i.val) (fun i => i.property)
  apply (Set.finite_range (fun i : T => Quot.mk Crossed.Equivalent i.val.val)).subset
  rintro _ ⟨X,hX,rfl⟩
  obtain ⟨i,hi,he⟩ := hT ⟨X,hX⟩
  exact ⟨⟨i,hi⟩,Quot.sound he⟩

/-- Pigeonhole form. The bound is uniform over all input families and the
two selected categories admit an actual crossed braided equivalence. -/
theorem exists_bound (k G : Type z) [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]
    (n : ℕ) :
    ∃ N : ℕ, ∀ X : Fin (N + 1) → Crossed.{v,w} k G,
      (∀ i, Nat.card (SimpleClass (X i).carrier) ≤ n) →
        ∃ i j, i ≠ j ∧ Nonempty (CrossedBraiding.CrossedEquivalence
          (X i).crossing (X j).crossing) := by
  let := Fintype.ofFinite G
  let J := {X : Crossed.{v,w} k G // Nat.card (SimpleClass X.carrier) ≤ n}
  obtain ⟨T,hT⟩ := finite_family_of_rank_le (fun i : J => i.val) (fun i => i.property)
  let s : Setoid J := Setoid.comap Subtype.val ⟨Crossed.Equivalent, equivalence⟩
  obtain ⟨N,hN⟩ := exists_bound_of_finite_quotient s (finite_quotient_of_representatives s T hT)
  exact ⟨N,fun X h => hN (fun i => ⟨X i,h i⟩)⟩

end Crossed
end CatLib.Gauging
