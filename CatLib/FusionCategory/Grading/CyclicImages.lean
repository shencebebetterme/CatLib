/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:57:53 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CyclicDegrees
public import CatLib.FusionCategory.Grading.ImageConstituents

/-! # Cyclic towers on the images of simple labels

Transport a cyclic extension by recording every degree that occurs over
a given simple. The quotient by the degrees of the unit accounts both
for degrees lost in a quotient and for degrees absent from a diagonal
block of a multifusion quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory BlockMorita
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k C D : Type*} [Field k] [IsAlgClosed k] [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D]
namespace TensorRelation
variable (R : TensorRelation k C D) {P Q : ObjectProperty C}

/-- A cyclic layer descends, possibly to a smaller cyclic group. -/
theorem image_cyclic (hp : IsTensorSubcategory P) (hq : IsTensorSubcategory Q)
    (h : IsCyclicFusionExtension P Q) : IsCyclicFusionExtension (R.image P) (R.image Q) := by
  obtain ⟨le,n,pos,d,_,neutral,mul⟩ := h
  let I := {i : SimpleClass C // Q i.rep}
  let u : I := ⟨fusionUnitClass k, hq.of_iso (fusionUnitClassRepIso k).symm hq.unit⟩
  have hu : d u = 0 := (neutral u).mp (hp.of_iso (fusionUnitClassRepIso k).symm hp.unit)
  let c : CyclicDegrees k D n := {
    grade x a := ∃ i : I, R.occurs i.val x ∧ d i = a
    unit := ⟨u,R.unit,hu⟩
    dual := by
      rintro x _ ⟨i,h,rfl⟩
      let := simple_rightDual k i.val.rep
      let j : I := ⟨fusionDualClass k i.val,
        hq.of_iso (SimpleClass.repOfIso _).symm (hq.dual i.property).2⟩
      have hj : d u = d i + d j := mul i j u (CyclicDegrees.unit_in_product k i.val)
      exact ⟨j,R.dual h,eq_neg_of_add_eq_zero_right (hj.symm.trans hu)⟩
    mul := by
      rintro x y z _ _ ⟨i,h,rfl⟩ ⟨j,t,rfl⟩ f
      obtain ⟨l,a,g,hg⟩ := R.mul (z := z) h t f
      let := mono_of_nonzero_from_simple hg
      let m : I := ⟨l,hq.of_mono g (hq.tensor i.property j.property)⟩
      exact ⟨m,a,mul i j m ⟨g,hg⟩⟩ }
  apply c.extension pos (R.image_mono le)
  · intro x
    rw [R.image_rep]
    constructor
    · rintro ⟨i,h,t⟩
      exact ⟨⟨i,le _ h⟩,t,(neutral _).mp h⟩
    · rintro ⟨i,t,h⟩
      exact ⟨i.val,(neutral i).mpr h,t⟩
  · intro x
    rw [R.image_rep]
    constructor
    · rintro ⟨i,h,t⟩
      exact ⟨_,⟨i,h⟩,t,rfl⟩
    · rintro ⟨_,i,t,_⟩
      exact ⟨i.val,i.property,t⟩

/-- Transport a tower, allowing the image of the trivial subcategory
to be the whole of a second tensor factor. -/
theorem cyclicTower (base : CyclicallyNilpotentSubcategory (R.image IsSumOfTensorUnits))
    (h : CyclicallyNilpotentSubcategory P) : CyclicallyNilpotentSubcategory (R.image P) := by
  induction h with
  | trivial => rwa [tensorSerreClosure_unit k]
  | extension prev hq grade ih =>
    exact .extension ih (R.image_tensor hq) (R.image_cyclic prev.isTensor hq grade)
end TensorRelation

namespace TensorConstituents

/-- Taking ordinary tensor constituents preserves cyclic towers. -/
theorem cyclicTower (R : TensorConstituents k C D) {P : ObjectProperty C}
    (h : CyclicallyNilpotentSubcategory P) : CyclicallyNilpotentSubcategory (R.image P) := by
  apply R.toTensorRelation.cyclicTower _ h
  rw [R.image_unit, ← tensorSerreClosure_unit k]
  exact .trivial

theorem cyclicallyNilpotent (R : TensorConstituents k C D) (surj : ∀ j, ∃ i, R.occurs i j)
    (h : CyclicallyNilpotentSubcategory (⊤ : ObjectProperty C)) :
    CyclicallyNilpotentSubcategory (⊤ : ObjectProperty D) :=
  R.image_top surj ▸ R.cyclicTower h

open scoped CatLib.SerreSubcategory
attribute [local instance] blockFusion

/-- Every diagonal block of a multifusion quotient inherits a cyclic tower. -/
theorem cyclic_diagonal (k : Type*) [Field k] [IsAlgClosed k] {A B : Type*}
    [Category* A] [Category* B] [FusionCategory k A] [MultifusionCategory k B]
    {U : B} [Simple U] (p : Retract U (𝟙_ B)) (F : A ⥤ B) [F.Additive] [F.Monoidal]
    (dom : IsDominant F) (h : CyclicallyNilpotentSubcategory (⊤ : ObjectProperty A)) :
    CyclicallyNilpotentSubcategory (⊤ : ObjectProperty (Block p p)) :=
  (diagonal k p F).cyclicallyNilpotent (diagonal_surjective k p F dom) h

end TensorConstituents
end CatLib
