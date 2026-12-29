/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:57:13 +08:00
-/
module

public import CatLib.Models.SlTwo.EvenWitt
public import CatLib.Classification.RankFive.AdjointThreeWitt

/-! # Joint independence of the adjoint Witt generators

For odd SU(2) levels the rank determines the level. The only possible
collision with adjoint SU(3) at level four would occur in rank five, but
the latter has a nontrivial dual pair. Hence all levels contribute
independent infinite cycles, also when restricted to the low ranks.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory TensorCategory
open scoped Classical DirectSum
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

theorem Model.PropertyS.tensor_of_eq_or_neg {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {X Y : Model k} (s : X.PropertyS) (t : Y.PropertyS)
    (h : classOf X = classOf Y ∨ classOf X = -classOf Y) :
    IsTensorEquivalent k X.C Y.C := by
  apply (isTensorEquivalent_iff k _ _).mpr
  rcases h with e|e
  · obtain ⟨F⟩ := (s.eq_iff t).mp e
    exact ⟨F.equiv,F.braided.toMonoidal,F.additive,F.linear⟩
  obtain ⟨F⟩ := (s.neg_iff t).mp e
  exact ⟨F.equiv,F.braided.toMonoidal,F.additive,F.linear⟩

namespace Adjoint

abbrev level (n : ℕ) := 2*n+3

def two (n : ℕ) : PrimitiveFamily (level n+2) :=
  SlTwo.EvenWitt.family (ℓ:=level n) (by unfold level;omega) (by unfold level;omega)

abbrev three := AdjointThreeFour.WittFamily.family

abbrev labels (n : ℕ) (z : RootLabel (level n+2)) :
    Fin (level n/2+1) ≃ SimpleClass ((two n).model z).C :=
  SlTwo.EvenWitt.labels (ℓ:=level n) (by unfold level;omega) (by unfold level;omega) z

theorem table (n : ℕ) (z : RootLabel (level n+2)) :
    categoryTable ℂ (labels n z) = SlTwo.evenTable (level n) :=
  SlTwo.EvenWitt.table (ℓ:=level n) (by unfold level;omega) (by unfold level;omega) z

theorem rank (n : ℕ) (z : RootLabel (level n+2)) :
    Nat.card (SimpleClass ((two n).model z).C) = n + 2 := by
  rw [Nat.card_congr (labels n z).symm,Nat.card_fin]
  unfold level
  omega

theorem level_injective {n m : ℕ} {z : RootLabel (level n+2)} {w : RootLabel (level m+2)}
    (h : classOf ((two n).model z) = classOf ((two m).model w) ∨
      classOf ((two n).model z) = -classOf ((two m).model w)) : n = m := by
  obtain ⟨E,_,_,_⟩ := (isTensorEquivalent_iff ℂ _ _).mp
    (((two n).property z).tensor_of_eq_or_neg ((two m).property w) h)
  have e := Nat.card_congr (SimpleClass.equivOfEquivalence E)
  rw [rank,rank] at e
  omega

theorem distinct (n : ℕ) (z : RootLabel (level n+2)) (w : RootLabel 7) :
    ¬ (classOf ((two n).model z) = classOf (three.model w) ∨
      classOf ((two n).model z) = -classOf (three.model w)) := by
  intro h
  obtain ⟨E,m,a,l⟩ := (isTensorEquivalent_iff ℂ _ _).mp
    (((two n).property z).tensor_of_eq_or_neg (three.property w) h)
  let q := (labels n z).trans (SimpleClass.equivOfEquivalence E)
  have e : categoryTable ℂ q = SlTwo.evenTable (level n) :=
    (categoryTable_of_equivalence E (labels n z)).trans (table n z)
  have all (i : SimpleClass (three.model w).C) : i = fusionDualClass ℂ i := by
    obtain ⟨j,rfl⟩ := q.surjective i
    exact ((SlTwo.evenTable_laws _).simple_labels ℂ q e).2 j
  have d := (AdjointThreeFour.laws.simple_labels ℂ _ (AdjointThreeFour.WittFamily.table w)).2 3
  have eq := (AdjointThreeFour.WittFamily.labels w).injective (d.trans (all _).symm)
  exact (by decide : RankFive.dual .adjointSU3Level4 3 ≠ 3) eq

variable {ι : Type*} (f : ι ↪ ℕ)

/-- The chosen odd levels together with the rank-five adjoint SU(3) family. -/
abbrev Index := (Σ i, RootPair (level (f i)+2)) ⊕ RootPair 7

def generator : Index f → Model ℂ
  | .inl ⟨i,x⟩ => (two (f i)).generator x
  | .inr y => three.generator y

theorem property : ∀ i, (generator f i).PropertyS
  | .inl ⟨i,x⟩ => (two (f i)).property x.root
  | .inr y => three.property y.root

theorem separated (i j : Index f) :
    classOf (generator f i) = classOf (generator f j) ∨
      classOf (generator f i) = -classOf (generator f j) → i = j := by
  intro h
  rcases i with ⟨i,x⟩|x <;> rcases j with ⟨j,y⟩|y
  · have e : i = j := f.injective (level_injective (z:=x.root) (w:=y.root) h)
    subst j
    rw [(two (f i)).separated x y h]
  · exact (distinct (f i) x.root y.root h).elim
  · apply (distinct (f j) y.root x.root _).elim
    rcases h with e|e
    · exact .inl e.symm
    exact .inr (neg_eq_iff_eq_neg.mpr e).symm
  exact congrArg Sum.inr (three.separated x y h)

theorem order : ∀ i, addOrderOf (classOf (generator f i)) = 0
  | .inl ⟨i,x⟩ => (two (f i)).order x.root
  | .inr y => three.order y.root

def subgroup : AddSubgroup (WittGroup ℂ) :=
  ⨆ i, AddSubgroup.zmultiples (classOf (generator f i))

theorem subgroup_le {H : AddSubgroup (WittGroup ℂ)} :
    subgroup f ≤ H ↔ (∀ i, (two (f i)).subgroup ≤ H) ∧ three.subgroup ≤ H := by
  constructor
  · intro h
    exact ⟨fun i => iSup_le fun x => (le_iSup _ (Sum.inl ⟨i,x⟩ : Index f)).trans h,
      iSup_le fun y => (le_iSup _ (Sum.inr y : Index f)).trans h⟩
  rintro ⟨a,b⟩
  refine iSup_le ?_
  rintro (⟨i,x⟩|y)
  · exact (le_iSup _ x).trans (a i)
  exact (le_iSup _ y).trans b

theorem le_propertyS : subgroup f ≤ propertySSubgroup ℂ :=
  iSup_le fun i => AddSubgroup.zmultiples_le.mpr (property f i).mem

variable [DecidableEq ι]

/-- A free basis for the combined family of all the indicated levels. -/
def coordinates : (⨁ _ : Index f, ℤ) ≃+ subgroup f :=
  PropertySProduct.coordinates _ (property f) (separated f) (m:=fun _ => 0) (order f)

@[simp] theorem coordinates_of (i : Index f) (z : ℤ) :
    (coordinates f (DirectSum.of (fun _ => ℤ) i z)).val = z • classOf (generator f i) :=
  PropertySProduct.coordinates_of _ (property f) (separated f) (m:=fun _ => 0) (order f) i z

end Adjoint
end CatLib.Witt
