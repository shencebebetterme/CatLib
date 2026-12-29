/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:08:27 +08:00
-/
module

public import CatLib.Models.Ising.BasedData
public import CatLib.Modular.DataEquiv

/-! # Lifting modular data equivalences between Ising categories

The vacuum and the fermion are characterized by twists `1` and `-1`.
This leaves the spin line as the only possible image of the spin line.
Every simultaneous matching of S and T therefore lifts to a linear
ribbon equivalence inducing precisely the given matching.
-/

@[expose] public section
noncomputable section
namespace CatLib.Ising.Marking
open CategoryTheory FusionCenter RibbonStructure
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {C D : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    [Category* D] [BraidedFusionCategory ℂ D] (Q : Marking C) (R : Marking D)
    (r : RibbonStructure C) (s : RibbonStructure D)

/-- The twist of the spin line is still a primitive sixteenth root when
one chooses the negative spin dimension. -/
theorem spin_twist_eighth : twistScalar ℂ r (Q.labels 2) ^ 8 = -1 := by
  obtain ⟨b,rfl⟩ := Q.ribbons.surjective r
  rw [Q.ribbons_twist, mul_pow]
  change (spinSign b 2 : ℂ) ^ 8 * (Q.charge : ℂ) ^ 8 = -1
  rw [Q.charge.property]
  cases b <;> norm_num [spinSign]

/-- All three simple labels can be read from T alone. -/
theorem label_of_twist (a : SimpleClass C) :
    Q.labels.symm a = if twistScalar ℂ r a = 1 then 0
      else if twistScalar ℂ r a = -1 then 1 else 2 := by
  obtain ⟨i,rfl⟩ := Q.labels.surjective a
  rw [Equiv.symm_apply_apply]
  fin_cases i
  · obtain ⟨b,rfl⟩ := Q.ribbons.surjective r
    rw [Q.ribbons_twist]
    norm_num [spinSign]
  · obtain ⟨b,rfl⟩ := Q.ribbons.surjective r
    rw [Q.ribbons_twist]
    norm_num [spinSign]
  · have h := Q.spin_twist_eighth r
    change (2 : Label) = if twistScalar ℂ r (Q.labels 2) = 1 then 0
      else if twistScalar ℂ r (Q.labels 2) = -1 then 1 else 2
    split_ifs with h₁ h₂
    · norm_num [h₁] at h
    · norm_num [h₂] at h
    · rfl

/-- Twist compatibility forces the prescribed permutation on all labels. -/
theorem labels_of_twist (f : SimpleClass C ≃ SimpleClass D)
    (t : ∀ a, twistScalar ℂ s (f a) = twistScalar ℂ r a) (i : Label) :
    f (Q.labels i) = R.labels i := by
  apply R.labels.symm_apply_eq.mp
  rw [R.label_of_twist s, t, ← Q.label_of_twist r, Equiv.symm_apply_apply]

include Q R

/-- Lift even an unmarked simultaneous S,T matching, with the prescribed
bijection on simple classes. No positivity hypothesis is needed. -/
theorem lift_data (f : SimpleClass C ≃ SimpleClass D)
    (a : ∀ i j, s.sMatrix ℂ (f i) (f j) = r.sMatrix ℂ i j)
    (t : ∀ i, twistScalar ℂ s (f i) = twistScalar ℂ r i) :
    ∃ E : LinearBraidedEquivalence ℂ C D,
      TensorCategory.PreservesTwist E.equiv.functor r.θ s.θ ∧
        SimpleClass.equivOfEquivalence E.equiv = f := by
  have e := Q.labels_of_twist R r s f t
  have h : EquivalentOver ℂ r s := by
    rw [Q.ribbon_iff_spin R]
    constructor
    · have eq := a (Q.labels 0) (Q.labels 2)
      rw [e,e,Q.labels_unit,R.labels_unit,sMatrix_vacuum_over,sMatrix_vacuum_over] at eq
      exact eq.symm
    · exact (t _).symm.trans (congrArg (twistScalar ℂ s) (e 2))
  obtain ⟨E,hE⟩ := h
  refine ⟨E,hE,?_⟩
  ext x
  obtain ⟨i,rfl⟩ := Q.labels.surjective x
  exact (Q.map_labels R E.equiv i).trans (e i).symm

/-- Ising modular data classify the ribbon category, even with no
distinguished vacuum in the comparison and either choice of ribbon. -/
theorem ribbon_iff_data : EquivalentOver ℂ r s ↔ TensorCategory.HaveSameModularData ℂ r.θ s.θ := by
  constructor
  · rintro ⟨E,h⟩
    exact (ModularDataEquiv.ofPreservesTwist ℂ r s E h).haveSameModularData
  · rintro ⟨_,_,f,a,t⟩
    obtain ⟨E,hE,_⟩ := Q.lift_data R r s f a t
    exact ⟨E,hE⟩

end CatLib.Ising.Marking
