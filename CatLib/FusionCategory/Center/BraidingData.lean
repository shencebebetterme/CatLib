/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:07:02 +08:00
-/
module

public import CatLib.FusionCategory.Center.NondegenerateLabels
public import CatLib.FusionCategory.Grading.FaithfulSimple
public import CatLib.FusionCategory.Grading.PointedCentralizer
public import CatLib.FusionCategory.Dimension.Commuting

/-! # The criterion on two gradings for a braiding in the nondegenerate case -/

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
attribute [local instance] FusionCategory.center
variable [Fintype (SimpleClass (Center C))]
local notation "Sub" => ClosedSimpleClasses k (Center C)
open Nondegenerate
local notation "FR" => fusionBasedRingData (C := C) k
local notation "I" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) k
variable (nd : IsMugerNondegenerate C)
local notation "L" => centerPairs k nd
variable {G : Type*} [Group G]
  (d f : Subgrading (fusionBasedRingData (C := C) k) G)

/-- The fusion subcategory being graded. -/
def gradedClasses : ClosedSimpleClasses k C where
  mem i := i ∈ d.carrier
  unit := d.mem_unit (fusionClassBasis_unit k)
  dual _ h := d.closed.dual h
  mul i j x a b h := d.closed.mul a b ((fusion_occurs_iff k i j x).mpr h)

omit [CharZero k] [Fintype (SimpleClass (Center C))] in
theorem spans_iff_join : d.Spans f ↔ gradedClasses k d ⊔ gradedClasses k f = ⊤ := by
  have e (i : I) : (gradedClasses k d ⊔ gradedClasses k f).mem i ↔
      ∃ a ∈ d.carrier, ∃ b ∈ f.carrier, (FR).Occurs a b i := by
    rw [ClosedSimpleClasses.mem_sup_iff_simple_product_of_commute _ _
      (fun _ _ _ _ => ⟨β_ _ _⟩)]
    constructor
    · rintro ⟨a,b,x,y,h⟩
      exact ⟨a,x,b,y,(fusion_occurs_iff k _ _ _).mpr h.ne'⟩
    rintro ⟨a,x,b,y,h⟩
    exact ⟨a,b,x,y,Nat.pos_of_ne_zero ((fusion_occurs_iff k _ _ _).mp h)⟩
  exact ⟨fun h => top_unique fun i _ => (e i).mpr (h i),
    fun h i => (e i).mp (by rw [h]; trivial)⟩

omit [CharZero k] [Fintype (SimpleClass (Center C))] in
theorem common_pointed (h : Function.Injective (d.combined f)) (i : d.common f) :
    IsTensorInvertible i.val.rep := by
  apply (tensor_dual_trivial_iff_invertible (k := k) _).mp
  apply (simpleSupport_unit_iff k _).mp
  rintro j ⟨g,hg⟩
  let := simple_rightDual k i.val.rep
  let e : (fusionDualClass k i.val).rep ≅ (i.val.repᘁ : C) := SimpleClass.repOfIso _
  let t := whiskerLeftIso i.val.rep e.symm
  have a : (FR).Occurs i.val ((FR).dual i.val) j := by
    apply (fusion_coeff_ne_zero_iff k _ _ _).mpr
    exact ⟨g ≫ t.hom,fun z => hg ((cancel_mono t.hom).mp (z.trans zero_comp.symm))⟩
  exact d.pointed_intersection f (fusionClassBasis_unit k) (d.degree_comm (fusionClassBasis_comm k)) h i a

/-- The third condition is a group isomorphism expressed on labels.
`Subgrading.combined_mul` gives multiplicativity on every product constituent. -/
def BraidingData : Prop :=
  gradedClasses k d ⊔ gradedClasses k f = ⊤ ∧
  (∀ i : d.common f, IsTensorInvertible i.val.rep) ∧ Function.Bijective (d.combined f)

/-- Theorem 4.1, the nondegenerate criterion. Matching products cover
all simples exactly when the projections generate and the combined
degree is surjective. Transversality forces injectivity and pointedness. -/
theorem braidingData_iff :
    BraidingData k d f ↔
      Transversal k ((L).fiberProduct d f).property (Alg) ∧
        ((L).fiberProduct d f).fpDim = fusionGlobalFPDim (C := C) k := by
  have c := d.degree_comm (fusionClassBasis_comm k)
  have tr : Transversal k ((L).fiberProduct d f).property (Alg) ↔
      Function.Injective (d.combined f) :=
    (transversal_pairs k nd (d.fiberProduct f)).trans (d.injective_iff f (fusionClassBasis_unit k) c).symm
  have dim (h : Transversal k ((L).fiberProduct d f).property (Alg)) :
      ((L).fiberProduct d f).fpDim = fusionGlobalFPDim (C := C) k ↔
        d.Spans f ∧ Function.Surjective (d.combined f) :=
    (dimension_pairs k nd (d.fiberProduct f) h).trans (d.matched_iff f c)
  constructor
  · rintro ⟨join,_,inj,surj⟩
    exact ⟨tr.mpr inj,(dim (tr.mpr inj)).mpr ⟨(spans_iff_join k d f).mpr join,surj⟩⟩
  rintro ⟨h,eq⟩
  obtain ⟨span,surj⟩ := (dim h).mp eq
  exact ⟨(spans_iff_join k d f).mp span,common_pointed k d f (tr.mp h),tr.mp h,surj⟩

end CatLib.FusionCenter
