/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:48:20 +08:00
-/
module

public import CatLib.FusionCategory.Center.BraidingData
public import CatLib.FusionCategory.Witt.IntegralBraided

/-! # Intersecting a centralizer with the positive section of the center -/

@[expose] public section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)]

theorem centralizer_labels (T : ClosedSimpleClasses k C) (X : C) :
    T.centralizer.property X ↔ ∀ i : SimpleClass C, T.mem i → Centralizes X i.rep := by
  rw [centralizer,centralizerClasses_property,braidedCentralizer_iff_simples]
  refine ⟨fun h i a => h i.rep inferInstance ((T.simple_rep i).mpr a),?_⟩
  intro h Y s a
  let i := SimpleClass.of Y
  let e := SimpleClass.repOfIso Y
  exact (h i ((T.simple_rep i).mp (T.isTensor.of_iso e.symm a))).of_mono_right e.inv

end CatLib.ClosedSimpleClasses
end

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits TensorIdentityAut
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
local notation "ZC" => Center C
local notation "Alg" => centralInductionObj k (𝟙_ C)
attribute [local instance] fusionCategory_center FusionCategory.center
local instance centerForProjection : BraidedFusionCategory k (Center C) := BraidedFusionCategory.ofExisting k _
variable [Fintype (SimpleClass (Center C))]
local notation "Sub" => ClosedSimpleClasses k (Center C)
open Nondegenerate
local notation "FR" => fusionBasedRingData (C := C) k
local notation "I" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) k
variable (nd : IsMugerNondegenerate C)
local notation "L" => centerPairs k nd
local notation "P" => Center.ofBraided C
local notation "R" => reverseBraided (A := C)
variable (S : ClosedSimpleClasses k (Center C))

def firstProjection : ClosedSimpleClasses k C :=
  gradedClasses k ((L).support S).fst

theorem mem_first (i : I) : (firstProjection k nd S).mem i ↔
    ∃ j, S.mem ((L).equiv (i,j)) := Iff.rfl

theorem centralizes_pair_label (X : C) (i j : I) :
    Centralizes ((P).obj X) ((L).equiv (i,j)).rep ↔ Centralizes X i.rep := by
  let e := braidedPairLabelRepIso (K := k) nd i j
  have n := centralizes_positive_negative (k := k) X j.rep
  constructor
  · intro h
    have nz : 𝟙 ((R).obj j.rep) ≠ 0 := fun z => id_nonzero j.rep (congrArg Center.Hom.f z)
    have c := (h.of_mono_right e.inv).cancel_right k n nz
    exact (centralizes_iff_braiding ..).mpr ((centralizes_positive_iff _ _).mp c)
  intro h
  exact ((centralizes_positive_positive (k := k) h).symm.tensor_left n.symm).symm.of_mono_right e.hom

/-- Positive lifts in S′ correspond to the centralizer of the first projection. -/
theorem positive_in_centralizer (X : C) :
    S.centralizer.property ((P).obj X) ↔ (firstProjection k nd S).centralizer.property X := by
  rw [S.centralizer_labels,(firstProjection k nd S).centralizer_labels]
  constructor
  · rintro h i ⟨j,mem⟩
    exact (centralizes_pair_label k nd X i j).mp (h _ mem)
  intro h a ha
  obtain ⟨⟨i,j⟩,rfl⟩ := (L).equiv.surjective a
  exact (centralizes_pair_label k nd X i j).mpr (h i ⟨j,ha⟩)

theorem positive_label (i : I) :
    S.mem ((L).equiv (i,u)) ↔ S.property ((P).obj i.rep) := by
  let a : (R).obj (u).rep ≅ 𝟙_ (Center C) := (R).mapIso (fusionUnitClassRepIso k) ≪≫
    (Functor.Monoidal.εIso (R)).symm
  let e := braidedPairLabelRepIso (K := k) nd i u ≪≫ whiskerLeftIso ((P).obj i.rep) a ≪≫ ρ_ _
  rw [← S.simple_rep]
  exact ⟨fun h => S.isTensor.of_iso e h,fun h => S.isTensor.of_iso e.symm h⟩

local notation "A" => firstProjection k nd S
local notation "K" => ClosedSimpleClasses.centralizer (firstProjection k nd S)

theorem positive_slice (self : S = S.centralizer) (i : I) :
    (K).mem i ↔ S.mem ((L).equiv (i,u)) := by
  rw [positive_label, ← (K).simple_rep, ← positive_in_centralizer, ← self]

/-- Intersect a self-centralizing subcategory with the positive section.
The adjoint inclusion follows from taking a matched pair times its dual. -/
theorem symmetric_slice (self : S = S.centralizer) :
    (K) ≤ (K).centralizer ∧ (K).centralizer.adjoint ≤ (K) := by
  rw [(A).doubleCentralizer_of_ambient_nondegenerate nd]
  constructor
  · exact fun i hi => (mem_first k nd S i).mpr ⟨u,(positive_slice k nd S self i).mp hi⟩
  apply (ClosedSimpleClasses.property_le_iff ..).mp
  rw [ClosedSimpleClasses.property_adjoint]
  intro X h x hx
  apply ((K).simple_rep x).mp
  have e : adjointSubcategory (A).property = simpleSupport ((FR).adjointSupport (A).mem) :=
    adjointSubcategory_support k (A).mem
  rw [e] at h
  refine (K).isTensor.of_generated k ?_ (h x hx)
  rintro y ⟨i,hi,occ⟩
  apply ((K).simple_rep y).mpr
  apply (positive_slice k nd S self y).mpr
  obtain ⟨j,hj⟩ := (mem_first k nd S i).mp hi
  let T := (L).support S
  have r : T.rel i j := hj
  exact T.mul r (T.dual r) occ (((FR).coeff_dual_unit (fusionClassBasis_unit k) j).trans_ne one_ne_zero)

end CatLib.FusionCenter
