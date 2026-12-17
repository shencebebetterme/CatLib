/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:19:46 +08:00
-/
module

public import CatLib.FusionCategory.Grading.NilpotentMass
public import CatLib.FusionCategory.Grading.TensorOrder
public import CatLib.FusionCategory.Grading.MaximalSymmetricGrading

/-! # Restriction of nilpotence and prime index steps in braided categories -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C
variable (nil : IsNilpotentFusion C)
attribute [local instance] fusionCategory
variable (S : ClosedSimpleClasses k C)

/-- The upper central series in a full subcategory maps into the
upper central series in the ambient category. -/
theorem upperCentral_obj (n : ℕ) (Y : S.Category) (h : tensorUpperCentral n Y) :
    tensorUpperCentral n Y.obj := by
  let := SimpleClass.fintype k S.Category
  let : S.property.ι.PreservesMonomorphisms := S.property.preservesMonomorphisms_ι_of_isNormalEpiCategory
  induction n generalizing Y with
  | zero => trivial
  | succ n ih =>
    have a : IsTensorSubcategory (tensorUpperCentral (C := C) (n+1)) := tensorSerreClosure_isTensor _
    let K := a.simpleClasses (k := k)
    let P := K.comapTensor S.property.ι
    have e (Z : S.Category) : P.property Z ↔ tensorUpperCentral (n+1) Z.obj := by
      rw [show P = K.comapTensor S.property.ι from rfl,K.comapTensor_property]
      exact Iff.of_eq (congrFun (IsTensorSubcategory.simpleClasses_property a (k := k)) _)
    apply (e _).mp
    apply h P.property P.isTensor (P.isTensor.serre k)
    rintro V ⟨X,hx,hS,⟨i⟩⟩
    apply P.isTensor.of_iso i.symm
    apply (e _).mpr
    exact fun _ _ _ closed => closed _ ⟨X.obj,ih X hx,S.simple_underlying X,⟨Iso.refl _⟩⟩

include nil in
theorem nilpotent_subcategory : IsNilpotentFusion S.Category := by
  obtain ⟨n,hn⟩ := nil
  refine ⟨n,fun X => ⟨fun h => ?_,units_le_upperCentral n X⟩⟩
  have t := (simpleSupport_unit_iff k X.obj).mpr ((hn _).mp (S.upperCentral_obj n X h))
  apply (simpleSupport_unit_iff k X).mp
  rintro i ⟨f,hf⟩
  apply S.simpleEquiv.injective
  apply Subtype.ext
  rw [S.unit_label]
  apply t
  let e := S.underlyingRepIso i
  refine ⟨e.hom ≫ f.hom,fun z => hf (ObjectProperty.hom_ext _ ?_)⟩
  change f.hom = 0
  rw [← cancel_epi e.hom,z,comp_zero]

end CatLib.ClosedSimpleClasses

namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
attribute [local instance] fusionCategory

/-- Every nontrivial subcategory has a faithful grading by a cyclic group
of prime order. No restriction on the number of prime divisors is needed. -/
theorem exists_prime_index (nil : IsNilpotentFusion C) (S : ClosedSimpleClasses k C)
    (ne : S ≠ trivial k) : ∃ (T : ClosedSimpleClasses k C) (r : ℕ),
      T ≤ S ∧ r.Prime ∧ S.natOrder = T.natOrder * r := by
  let := SimpleClass.fintype k S.Category
  let U := fusionUniversalGradingGroup k S.Category
  let d := fusionUniversalGrading k S.Category
  have full := fusionUniversalGrading_faithful k S.Category
  cases subsingleton_or_nontrivial U
  case inl =>
    apply (ne (le_antisymm _ S.trivial_le)).elim
    apply (S.property_le_iff _).mp
    rw [S.property_eq_units_of_trivial_grading nil]
    exact fun X hx => (trivial_property X).mpr hx
  case inr =>
    let : Finite U := fusionUniversalGradingGroup_finite k S.Category
    let : IsMulCommutative U := (fusionBasedRingData (C := S.Category) k).faithfulGrading_isMulCommutative
      (fusionBasedRingData_isFusion k).2 d full (fusionClassBasis_comm k)
    let : Group.IsSolvable U := Group.isSolvable_of_comm (fun a b => mul_comm' a b)
    obtain ⟨r,hr,f,surj⟩ := exists_prime_cyclic_quotient U
    let g : FusionGrading k S.Category (Multiplicative (ZMod r)) :=
      ⟨f ∘ d.degree, fun i j l h => (congrArg f (d.mul_degree i j l h)).trans (map_mul ..)⟩
    let := Fact.mk hr
    refine ⟨S.neutralLabels g,r,fun _ h => h.1,hr,?_⟩
    have e := S.neutral_fpDim g (surj.comp full)
    rw [Fintype.card_multiplicative,ZMod.card,← natOrder_cast nil,← natOrder_cast nil,mul_comm] at e
    exact_mod_cast e

end CatLib.ClosedSimpleClasses
