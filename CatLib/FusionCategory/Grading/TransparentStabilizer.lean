/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:36:09 +08:00
-/
module

public import CatLib.FusionCategory.Grading.StabilizerIndex
public import CatLib.FusionCategory.Symmetric.DeligneConsequences
public import CatLib.FusionCategory.Symmetric.DrinfeldTrace
public import CatLib.FusionCategory.Symmetric.TrivializingAlgebra

/-! # Transparent stabilizers are Tannakian -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe w
variable {k : Type w} {C : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C
variable (nil : IsNilpotentFusion C)
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) k
attribute [local instance] fusionCategory
local notation "oneLabel" => fusionUnitClass (C := C) k
local notation "γ" => fusionUniversalGrading k C
local notation "D" => FusionGrading.neutralClasses (fusionUniversalGrading k C)
local notation "U" => fusionUniversalGradingGroup k C
open FusionCenter FiniteGroupRepresentations
set_option maxHeartbeats 800000

omit [CharZero k] in
@[instance_reducible] def symmetryOfTransparent (Q : Sub) (central : Q ≤ (⊤ : Sub).centralizer) :
    SymmetricCategory Q.Category where
  symmetry X Y := by
    apply ObjectProperty.hom_ext
    have hx := (property_le_iff ..).mpr central X.obj X.property
    rw [centralizer,centralizerClasses_property,property_top] at hx
    exact hx Y.obj True.intro

omit [CharZero k] in
/-- Every simple in a transparent stabilizer has Drinfeld dimension one. -/
theorem positive_of_stabilizer (Q : Sub) (central : Q ≤ (⊤ : Sub).centralizer)
    (i : I) (st : Q ≤ leftStabilizer k i.rep) :
    letI := Q.symmetryOfTransparent central
    IsPositiveSymmetricOver k Q.Category := by
  let := Q.symmetryOfTransparent central
  intro j
  refine ⟨1,?_⟩
  rw [Nat.cast_one,symmetricDimension_eq_drinfeldDimension,← drinfeldDimension_map k Q.property.ι]
  have c := (property_le_iff ..).mpr central j.rep.obj j.rep.property
  rw [centralizer,centralizerClasses_property,property_top] at c
  have h := st (Q.simpleEquiv j).property
  let e := Q.underlyingRepIso j
  by_contra ne
  apply not_tensor_iso_of_drinfeldDimension k (c i.rep True.intro) ne
  exact ⟨whiskerRightIso e.symm i.rep ≪≫ h.2.some⟩

/-- Realize a transparent Tannakian subcategory by a representation embedding
and compute the dimension and support of its regular algebra. -/
theorem exists_regular_embedding (Q : Sub) (central : Q ≤ (⊤ : Sub).centralizer)
    (tan : letI := Q.symmetryOfTransparent central
           IsTannakian k Q.Category) :
    ∃ (G : Type w) (_ : Group G) (_ : Fintype G) (F : FDRep k G ⥤ C)
      (_ : F.Braided) (_ : F.Additive) (_ : F.Linear k) (_ : F.Full) (_ : F.Faithful),
      Q.property (Deequivariantization.algebra F).X ∧
        fusionFPDim k (Deequivariantization.algebra F).X = Q.fpDim := by
  let := Q.symmetryOfTransparent central
  obtain ⟨G,group,finite,⟨E⟩⟩ := (isTannakian_iff_exists_fdRep k Q.Category).mp tan
  let := Fintype.ofFinite G
  let : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let := symmetricFusionStructure k G
  let F := E.symm.equiv.functor ⋙ Q.property.ι
  refine ⟨G,group,inferInstance,F,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    (E.symm.equiv.functor.obj (functions k G)).property,?_⟩
  let b : Module.Basis G k (functions k G) := Pi.basisFun k G
  change fusionFPDim k (F.obj (functions k G)) = fusionGlobalFPDim (C := Q.Category) k
  rw [fusionFPDim_map k F (fun X Y => (Functor.Monoidal.μIso F X Y).symm)
    (Functor.Monoidal.εIso F).symm, fusionFPDim_eq_finrank, Module.finrank_eq_nat_card_basis b,
    fusionGlobalFPDim_equivalence k E.equiv, FiniteGroupRepresentations.globalFPDim]

/-- The regular function algebra of a transparent Tannakian subcategory,
viewed in the ambient category. -/
theorem exists_regular_algebra (Q : Sub) (central : Q ≤ (⊤ : Sub).centralizer)
    (tan : letI := Q.symmetryOfTransparent central
           IsTannakian k Q.Category) :
    ∃ (A : C) (_ : MonObj A), IsConnectedEtaleAlgebraObject k A ∧
      Q.property A ∧ fusionFPDim k A = Q.fpDim := by
  obtain ⟨G,g,f,F,b,a,l,full,faith,h,dim⟩ := Q.exists_regular_embedding central tan
  exact ⟨_,_,Deequivariantization.functionAlgebra_connectedEtale F,h,dim⟩

include nil in
theorem transparent_prime_complement (proper : ∀ S : Sub, S < ⊤ → S.HasHallFactors)
    (Q : Sub) (central : Q ≤ (⊤ : Sub).centralizer) (prime : Q.natOrder.Prime)
    (pt : ∀ g, Q.mem g → IsTensorInvertible g.rep) (m : ℕ)
    (cop : m.Coprime Q.natOrder) (size : (⊤ : Sub).natOrder = m * Q.natOrder) :
    ∃ P : Sub, P.natOrder = m := by
  apply prime_complement nil proper Q prime pt m cop size
  intro g i mem ne fix
  have st := prime_le_stabilizer nil Q prime mem (pt g mem) ne fix
  let := Q.symmetryOfTransparent central
  have pos := Q.positive_of_stabilizer central i st
  obtain ⟨A,mon,et,qa,dim⟩ := Q.exists_regular_algebra central pos.isTannakian
  exact prime_square_of_stabilizer nil i et ((property_le_iff ..).mpr st A qa)
    prime (dim.trans (natOrder_cast nil Q).symm)

end CatLib.ClosedSimpleClasses
