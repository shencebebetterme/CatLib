/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:58:57 +08:00
-/
module

public import CatLib.FusionRing.Grading.FiberProductUnique
public import CatLib.FusionCategory.Grading.SubcategoryLabels
public import CatLib.FusionCategory.SubcategoryLattice

/-! # Fusion subcategories in a product labelling -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {k : Type*} [Field k] [IsAlgClosed k] {C D E : Type*} [Category* C] [Category* D]
  [Category* E] [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
  [Fintype (SimpleClass C)] [Fintype (SimpleClass D)] [Fintype (SimpleClass E)]
local notation "R" => fusionBasedRingData (C := C) k
local notation "S" => fusionBasedRingData (C := D) k
local notation "T" => fusionBasedRingData (C := E) k

theorem fusion_occurs_iff (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)] (i j x : SimpleClass C) :
    (fusionBasedRingData k).Occurs i j x ↔ fusionMultiplicity k i.rep j.rep x.rep ≠ 0 := by
  change (fusionClassBasis k).repr (fusionClassBasis k i * fusionClassBasis k j) x ≠ 0 ↔ _
  rw [fusionClassBasis_mul_coeff,Nat.cast_ne_zero]

/-- Simple pairs that multiply componentwise. This also accommodates
two commuting copies of a category inside its center. -/
structure PairLabels (k : Type*) [Field k] [IsAlgClosed k] (C D E : Type*) [Category* C]
    [Category* D] [Category* E] [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    [Fintype (SimpleClass C)] [Fintype (SimpleClass D)] [Fintype (SimpleClass E)] where
  equiv : SimpleClass C × SimpleClass D ≃ SimpleClass E
  unit : equiv (fusionUnitClass k,fusionUnitClass k) = fusionUnitClass k
  fusion : ∀ i j l, fusionMultiplicity k (equiv i).rep (equiv j).rep (equiv l).rep =
    fusionMultiplicity k i.1.rep j.1.rep l.1.rep * fusionMultiplicity k i.2.rep j.2.rep l.2.rep

namespace PairLabels
variable (L : PairLabels k C D E)

theorem occurs (i j l : SimpleClass C × SimpleClass D) :
    (T).Occurs (L.equiv i) (L.equiv j) (L.equiv l) ↔
      (R).Occurs i.1 j.1 l.1 ∧ (S).Occurs i.2 j.2 l.2 := by
  rw [fusion_occurs_iff,L.fusion,mul_ne_zero_iff,fusion_occurs_iff,fusion_occurs_iff]

theorem dual (i : SimpleClass C × SimpleClass D) :
    L.equiv (fusionDualClass k i.1,fusionDualClass k i.2) = fusionDualClass k (L.equiv i) := by
  let j := (fusionDualClass k i.1,fusionDualClass k i.2)
  let u := (fusionUnitClass (C := C) k,fusionUnitClass (C := D) k)
  have h : (fusionMultiplicity k (L.equiv j).rep (L.equiv i).rep (L.equiv u).rep : ℤ) = 1 := by
    rw [L.fusion,Nat.cast_mul]
    simp [u,j,fusionMultiplicity_unit]
  rw [show L.equiv u = _ from L.unit,fusionMultiplicity_unit] at h
  split at h
  · assumption
  · contradiction

def support (U : ClosedSimpleClasses k E) : PairSupport (R) (S) where
  rel i j := U.mem (L.equiv (i,j))
  unit := ⟨fusionUnitClass k,fusionUnitClass k,fusionClassBasis_unit k,fusionClassBasis_unit k,
    by rw [L.unit]; exact U.unit⟩
  dual {i j} h := by
    change U.mem (L.equiv (fusionDualClass k i,fusionDualClass k j))
    rw [L.dual (i,j)]
    exact U.dual _ h
  mul {i j a b x y} hi ha u v := U.mul _ _ _ hi ha
    ((fusion_occurs_iff k _ _ _).mp ((L.occurs (i,j) (a,b) (x,y)).mpr ⟨u,v⟩))

def subcategory (P : PairSupport (R) (S)) : ClosedSimpleClasses k E :=
  ClosedSimpleClasses.ofTensorClosed k (fun x => P.rel (L.equiv.symm x).1 (L.equiv.symm x).2) (by
    obtain ⟨i,j,e,h,m⟩ := P.unit
    have a : i = fusionUnitClass k := (R).basis.injective (e.trans (fusionClassBasis_unit k).symm)
    have b : j = fusionUnitClass k := (S).basis.injective (h.trans (fusionClassBasis_unit k).symm)
    subst i j
    rwa [← L.unit,Equiv.symm_apply_apply]) (by
      intro i j l
      obtain ⟨i,rfl⟩ := L.equiv.surjective i
      obtain ⟨j,rfl⟩ := L.equiv.surjective j
      obtain ⟨l,rfl⟩ := L.equiv.surjective l
      simp only [Equiv.symm_apply_apply]
      intro x y z
      exact (L.occurs i j l).mp ((fusion_occurs_iff k _ _ _).mpr z) |>.elim (P.mul x y))

theorem mem_subcategory (P : PairSupport (R) (S)) (i : SimpleClass C) (j : SimpleClass D) :
    (L.subcategory P).mem (L.equiv (i,j)) ↔ P.rel i j := by
  change P.rel (L.equiv.symm _).1 (L.equiv.symm _).2 ↔ _
  rw [Equiv.symm_apply_apply]

/-- Projection to the support of pairs is a bijection. -/
def supportEquiv (L : PairLabels k C D E) : ClosedSimpleClasses k E ≃ PairSupport (R) (S) where
  toFun := L.support
  invFun := L.subcategory
  left_inv U := by
    have e (x : SimpleClass E) : (L.subcategory (L.support U)).mem x ↔ U.mem x := by
      obtain ⟨⟨i,j⟩,rfl⟩ := L.equiv.surjective x
      exact L.mem_subcategory _ i j
    exact le_antisymm (fun x => (e x).mp) (fun x => (e x).mpr)
  right_inv P := PairSupport.ext (L.mem_subcategory P)

end PairLabels
end CatLib
