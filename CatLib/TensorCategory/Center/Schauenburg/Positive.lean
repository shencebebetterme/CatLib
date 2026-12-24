/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:59:07 +08:00
-/
module

public import CatLib.TensorCategory.Center.Schauenburg.CentralAlgebra
public import CatLib.TensorCategory.Condensation.CentralTensor

/-! # Essential surjectivity of positive central descent

The preimage of a central right module is the same module equipped with
the half-braiding recovered by testing on free modules. This proves
Schauenburg, Corollary 4.5, for the existing descent functor, without
finiteness, semisimplicity or separability assumptions.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralCondensation
open CategoryTheory Category MonoidalCategory Limits BraidedCategory RightModules MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  (A : C) [MonObj A] [IsCommMonObj A]

/-- The central algebra determined by the positive braiding. -/
@[instance_reducible, local instance] def positive : CentralMonObj A where
  half := ((Center.ofBraided C).obj A).2
  one X := by
    rw [← braiding_tensorUnit_left]
    exact braiding_naturality_left η[A] X
  mul X := by
    have h := braiding_naturality_left μ[A] X
    rw [braiding_tensor_left_hom] at h
    exact h
  comm := IsCommMonObj.mul_comm A

variable [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

variable (X : Center (RightModules A))
local notation "P" => Mon.X (centralAlgebra A)
local notation "J" => CategoryTheory.Equivalence.functor (Schauenburg.toLocal A)

/-- An explicit local module over the positive lift, before any colimit
assumptions on the center. -/
def preimage : LocalModules (P) := by
  let Y := (J).obj X
  let B : RightModules (P) := ofAction (A := (P)) (X := Y.obj.A) {
    act := Y.obj.a
    unit := by
      apply Center.ext
      change X.1.A ◁ (𝟙 _ ≫ η[A]) ≫ X.1.a = (ρ_ X.1.A).hom
      rw [id_comp]
      exact X.1.action.unit
    assoc := by
      apply Center.ext
      simp only [Center.comp_f, Center.whiskerLeft_f, Center.associator_inv_f, Center.whiskerRight_f]
      change X.1.A ◁ (𝟙 _ ≫ μ[A]) ≫ X.1.a =
        (α_ X.1.A A A).inv ≫ X.1.a ▷ A ≫ X.1.a
      rw [id_comp]
      exact X.1.action.assoc }
  exact ⟨B, Y.property⟩

/-- Descending this local module recovers the given half-braiding exactly. -/
theorem preimage_crossing (N : RightModules A) :
    crossing A (preimage A X) N = (X.2.β N).hom := by
  apply Monad.Algebra.Hom.ext
  apply (cancel_epi (tensorQuotient X.1 N)).mp
  exact (quotient_crossing A (preimage A X) N).trans (Schauenburg.module_crossing A X N).symm

def recover : (toCenter A).obj (preimage A X) ≅ X := by
  let f : (toCenter A).obj (preimage A X) ⟶ X := ⟨𝟙 X.1, fun N => by
    change 𝟙 X.1 ▷ N ≫ _ = crossing A (preimage A X) N ≫ N ◁ 𝟙 X.1
    erw [preimage_crossing, id_whiskerRight, whiskerLeft_id, id_comp, comp_id]⟩
  have : IsIso f.f := inferInstanceAs (IsIso (𝟙 X.1))
  exact Center.isoMk f

/-- Descent is an equivalence of categories already over the base
coequalizers. Its essential surjectivity is witnessed by `recover`. -/
theorem toCenter_isEquivalence : (toCenter A).IsEquivalence where
  faithful := (fullyFaithful A).faithful
  full := (fullyFaithful A).full
  essSurj := ⟨fun X => ⟨preimage A X, ⟨recover A X⟩⟩⟩

variable [HasCoequalizers (Center C)]
  [∀ X : Center C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : Center C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

attribute [local instance] Center.TensorColimits.createsShape toCenter_isEquivalence

/-- Schauenburg, Corollary 4.5, with the original central descent functor. -/
def positiveEquivalence :
    BraidedEquivalence (LocalModules (P)) (Center (RightModules A)) where
  equiv := (toCenter A).asEquivalence
  braided := toCenterBraided A

end CatLib.CentralCondensation
