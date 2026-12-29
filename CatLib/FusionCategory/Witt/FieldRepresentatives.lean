/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:50:14 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.FieldKernel
public import CatLib.FusionCategory.Witt.MinimalDimension
public import CatLib.FusionCategory.Finiteness.RibbonRules
public import CatLib.FusionCategory.Witt.TensorList

/-! # Fusion rules of Witt representatives under change of scalars

Simultaneous change of field on representatives keeps the full fusion rule,
all ribbon twists under one identification of the roots of unity, and
global Frobenius–Perron dimension. In particular minimality of a
representative can be checked after scalar transport, without assuming
a descent theorem for arbitrary connected étale algebras.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
open scoped TensorProduct ScalarExtension
attribute [local instance] ScalarExtension.linear ScalarExtension.monoidalLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section
variable {K : Type} {L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]
    {B : Type 1} [Category.{0} B] [BraidedFusionCategory K B]
    {C D : Type*} [Category* C] [Category* D]
    [BraidedFusionCategory L C] [BraidedFusionCategory M D]

/-- A scalar-extension model supplies the semilinear functor from its
field of definition, even across different universes of scalars. -/
def BraidedBaseChange.ofExtension
    (E : LinearBraidedEquivalence L (ScalarExtension K L B) C) : BraidedBaseChange K L B C where
  field := algebraMap K L
  F := ScalarExtension.of K L B ⋙ E.equiv.functor
  map_smul a f := by rw [Functor.comp_map,ScalarExtension.of_smul,Functor.map_smul]; rfl
  finrank X Y := by
    let i := ScalarExtension.of K L B
    exact (show Module.finrank L (L ⊗[K] (X ⟶ Y)) = _ from Module.finrank_baseChange ..).symm.trans
      (LinearEquiv.ofBijective (E.equiv.functor.mapLinearMap L)
        (E.equiv.fullyFaithfulFunctor.map_bijective (i.obj X) (i.obj Y))).finrank_eq

/-- Identify simple labels through the common field of definition. -/
def BraidedScalarComparison.labels [IsAlgClosed K] [IsAlgClosed L] [IsAlgClosed M]
    (r : BraidedScalarComparison K L M C D) : SimpleClass C ≃ SimpleClass D :=
  (BraidedBaseChange.ofExtension r.left).labels.symm.trans
    (BraidedBaseChange.ofExtension r.right).labels

/-- Regard a pair of scalar-extension equivalences as a common form,
with lifts of all simple representatives. -/
def BraidedScalarComparison.common [IsAlgClosed K] [IsAlgClosed L] [IsAlgClosed M] [CharZero K]
    (r : BraidedScalarComparison K L M C D) : CommonBraidedForm L M C D :=
  let a := BraidedBaseChange.ofExtension r.left
  let b := BraidedBaseChange.ofExtension r.right
  { K := K, B := r.B, left := a, right := b
    labels := r.labels
    lift i := (a.labels.symm i).rep
    leftIso i := eqToIso (congrArg SimpleClass.rep (a.labels.apply_symm_apply i).symm) ≪≫ a.repIso _
    rightIso _ := b.repIso _ }

end

namespace Witt

variable {K : Type} {L M : Type*} [Field K] [Field L] [Field M]
    [IsAlgClosed K] [IsAlgClosed L] [IsAlgClosed M] [CharZero L] [CharZero M]

/-- A nondegenerate representative of a specified rank and global FP dimension. -/
def HasRepresentative (x : WittGroup L) (r : ℕ) (d : ℝ) : Prop :=
  ∃ X : Model L, classOf X = x ∧ Nat.card (SimpleClass X.C) = r ∧
    fusionGlobalFPDim (C:=X.C) L = d

theorem Model.representative (X : Model L) :
    HasRepresentative (classOf X) (Nat.card (SimpleClass X.C)) (fusionGlobalFPDim (C:=X.C) L) :=
  ⟨X,rfl,rfl,rfl⟩

omit [CharZero L] in
theorem Model.pointed_iff_nat_card (X : Model L) :
    IsPointedTensorCategory (C:=X.C) ↔
      fusionGlobalFPDim (C:=X.C) L = Nat.card (SimpleClass X.C) := by
  let := SimpleClass.fintype L X.C
  rw [Nat.card_eq_fintype_card,pointed_iff_globalFPDim_eq_rank L]

theorem nonpointed_rank_iff (x : WittGroup L) (r : ℕ) :
    (∃ X : Model L, (Nat.card (SimpleClass X.C) = r ∧
      ¬ IsPointedTensorCategory (C:=X.C)) ∧ classOf X = x) ↔
      ∃ d : ℝ, d ≠ r ∧ HasRepresentative x r d := by
  constructor
  · rintro ⟨X,⟨rfl,p⟩,rfl⟩
    exact ⟨_,mt X.pointed_iff_nat_card.mpr p,X.representative⟩
  rintro ⟨d,ne,X,rfl,rfl,rfl⟩
  exact ⟨X,⟨rfl,mt X.pointed_iff_nat_card.mp ne⟩,rfl⟩

/-- A Witt group identification respecting realization, fusion and ribbon structures.
The same identification of roots is used for every category. -/
def TransportsModels (e : WittGroup L ≃+ WittGroup M)
    (j : CommMonoid.torsion L ≃* CommMonoid.torsion M) : Prop :=
  ∀ X : Model L, ∃ Y : Model M, classOf Y = e (classOf X) ∧
    Nonempty (RibbonRuleComparison j X.C Y.C)

namespace TransportsModels

variable {e : WittGroup L ≃+ WittGroup M} {j : CommMonoid.torsion L ≃* CommMonoid.torsion M}
    (a : TransportsModels e j)
include a

theorem trans {N : Type*} [Field N] [IsAlgClosed N] [CharZero N] {f : WittGroup M ≃+ WittGroup N}
    {i : CommMonoid.torsion M ≃* CommMonoid.torsion N} (b : TransportsModels f i) :
    TransportsModels (e.trans f) (j.trans i) := by
  intro X
  obtain ⟨Y,h,⟨u⟩⟩ := a X
  obtain ⟨Z,g,⟨v⟩⟩ := b Y
  exact ⟨Z,g.trans (congrArg f h),⟨u.trans v⟩⟩

theorem representative {x : WittGroup L} {r : ℕ} {d : ℝ}
    (h : HasRepresentative x r d) : HasRepresentative (e x) r d := by
  obtain ⟨X,rfl,c,t⟩ := h
  obtain ⟨Y,p,⟨m⟩⟩ := a X
  exact ⟨Y,p,(Nat.card_congr m.labels.symm).trans c,m.fusion.globalFPDim.symm.trans t⟩

theorem representative_iff {i : CommMonoid.torsion M ≃* CommMonoid.torsion L}
    (b : TransportsModels e.symm i)
    (x : WittGroup L) (r : ℕ) (d : ℝ) :
    HasRepresentative (e x) r d ↔ HasRepresentative x r d := by
  refine ⟨fun h => ?_,a.representative⟩
  simpa only [e.symm_apply_apply] using b.representative h

variable (X : Model L)

/-- A choice of representative preserving the entire fusion rule. -/
def model : Model M := (a X).choose

theorem model_class : classOf (a.model X) = e (classOf X) := (a X).choose_spec.1

def comparison : RibbonRuleComparison j X.C (a.model X).C := (a X).choose_spec.2.some

theorem model_rule :
    FusionTable.Relabels (categoryRule L X.C) (categoryRule M (a.model X).C) :=
  ⟨_,(a.comparison X).fusion⟩

theorem model_dim : fusionGlobalFPDim (C:=(a.model X).C) M = fusionGlobalFPDim (C:=X.C) L :=
  (a.comparison X).fusion.globalFPDim.symm

theorem model_rank : Nat.card (SimpleClass (a.model X).C) = Nat.card (SimpleClass X.C) :=
  Nat.card_congr (a.comparison X).labels.symm

theorem model_pointed :
    IsPointedTensorCategory (C:=(a.model X).C) ↔ IsPointedTensorCategory (C:=X.C) := by
  rw [(a.model X).pointed_iff_nat_card,X.pointed_iff_nat_card,a.model_rank,a.model_dim]

end TransportsModels

section
variable [Algebra K L] [Algebra K M] (f : Comparison K L M) (g : Comparison K M L)

theorem Comparison.transportsModels : TransportsModels f.equiv
    ((TorsionRoots.equiv (algebraMap K L)).symm.trans (TorsionRoots.equiv (algebraMap K M))) := by
  intro X
  obtain ⟨Y,⟨r⟩,_,t⟩ := f.ordinary X
  let : CharZero K := ⟨fun i j h => Nat.cast_injective (R:=L)
    (by simpa using congrArg (algebraMap K L) h)⟩
  exact ⟨Y,t.symm,⟨r.common.ribbonRules⟩⟩

theorem Comparison.representative {x : WittGroup L} {r : ℕ} {d : ℝ}
    (h : HasRepresentative x r d) : HasRepresentative (f.equiv x) r d :=
  f.transportsModels.representative h

theorem Comparison.representative_iff (e : g.equiv = f.equiv.symm)
    (x : WittGroup L) (r : ℕ) (d : ℝ) :
    HasRepresentative (f.equiv x) r d ↔ HasRepresentative x r d :=
  f.transportsModels.representative_iff (e ▸ g.transportsModels) x r d

end

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]

/-- One scalar comparison preserves all representative fusion rules
in both directions and identifies the entire Ising subgroup. -/
theorem exists_field_transport :
    ∃ (t : WittGroup k ≃+ WittGroup ℂ) (j : CommMonoid.torsion k ≃* CommMonoid.torsion ℂ),
      TransportsModels t j ∧ TransportsModels t.symm j.symm ∧
      (isingSubgroup k).map t.toAddMonoidHom = isingSubgroup ℂ := by
  obtain ⟨K,b,c,d,⟨e⟩⟩ := BraidedBaseChange.exists_small_field k
  let := (BraidedBaseChange.scalarMap e).toAlgebra
  let j : algebraicClosure ℚ k →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let := (j.toRingHom.comp e.toRingHom).toAlgebra
  let f (X : Model k) : SmallForm K X := (SmallForm.exists_form e rfl X).some
  let a := SmallForm.down f e rfl
  let t : Comparison K K ℂ := SuperWitt.Realization.ordinaryComparison
  let u : Comparison K ℂ K := SuperWitt.Realization.ordinaryComparison
  refine ⟨a.equiv.trans t.equiv,_,a.transportsModels.trans t.transportsModels,
    u.transportsModels.trans (SmallForm.up f e rfl).transportsModels,?_⟩
  change (isingSubgroup k).map (t.equiv.toAddMonoidHom.comp (SmallForm.hom f)) = _
  rw [← AddSubgroup.map_map,SuperWitt.map_ising_of_descent f e rfl]
  exact ChangeField.map_isingSubgroup K K ℂ

/-- The comparison depends on a choice of embedding of the algebraic scalars. -/
def fieldComparison : WittGroup k ≃+ WittGroup ℂ := (exists_field_transport k).choose

/-- The identification of roots implicit in the scalar comparison. -/
def fieldRoots : CommMonoid.torsion k ≃* CommMonoid.torsion ℂ :=
  (exists_field_transport k).choose_spec.choose

theorem fieldComparison_transport : TransportsModels (fieldComparison k) (fieldRoots k) :=
  (exists_field_transport k).choose_spec.choose_spec.1

theorem fieldComparison_inverse :
    TransportsModels (fieldComparison k).symm (fieldRoots k).symm :=
  (exists_field_transport k).choose_spec.choose_spec.2.1

theorem fieldComparison_representative (x : WittGroup k) (r : ℕ) (d : ℝ) :
    HasRepresentative (fieldComparison k x) r d ↔ HasRepresentative x r d :=
  (fieldComparison_transport k).representative_iff (fieldComparison_inverse k) x r d

theorem fieldComparison_ising :
    (isingSubgroup k).map (fieldComparison k).toAddMonoidHom = isingSubgroup ℂ :=
  (exists_field_transport k).choose_spec.choose_spec.2.2

theorem exists_field_comparison :
    ∃ t : WittGroup k ≃+ WittGroup ℂ,
      (∀ x r d, HasRepresentative (t x) r d ↔ HasRepresentative x r d) ∧
      (isingSubgroup k).map t.toAddMonoidHom = isingSubgroup ℂ :=
  ⟨fieldComparison k,fieldComparison_representative k,fieldComparison_ising k⟩

/-- Restrict the field comparison to one of the identified subgroups. -/
def comparisonSubgroup {A : AddSubgroup (WittGroup k)} {B : AddSubgroup (WittGroup ℂ)}
    (e : A.map (fieldComparison k).toAddMonoidHom = B) : B ≃+ A :=
  (((fieldComparison k).addSubgroupMap A).trans (AddEquiv.addSubgroupCongr e)).symm

theorem comparisonSubgroup_val {A : AddSubgroup (WittGroup k)} {B : AddSubgroup (WittGroup ℂ)}
    (e : A.map (fieldComparison k).toAddMonoidHom = B) (a : B) :
    fieldComparison k (comparisonSubgroup k e a).val = a.val :=
  congrArg Subtype.val ((comparisonSubgroup k e).symm_apply_apply a)

theorem fieldComparison_nonpointed (x : WittGroup k) (r : ℕ) :
    (∃ Y : Model ℂ, (Nat.card (SimpleClass Y.C) = r ∧
      ¬ IsPointedTensorCategory (C:=Y.C)) ∧ classOf Y = fieldComparison k x) ↔
    (∃ X : Model k, (Nat.card (SimpleClass X.C) = r ∧
      ¬ IsPointedTensorCategory (C:=X.C)) ∧ classOf X = x) := by
  rw [nonpointed_rank_iff,nonpointed_rank_iff]
  simp_rw [fieldComparison_representative]

namespace Model

/-- Transport a complex representative back along the chosen comparison. -/
def overField (Y : Model ℂ) : Model k := (fieldComparison_inverse k).model Y

theorem overField_class (Y : Model ℂ) : fieldComparison k (classOf (Y.overField k)) = classOf Y :=
  (fieldComparison k).eq_symm_apply.mp ((fieldComparison_inverse k).model_class Y)

theorem overField_rule (Y : Model ℂ) :
    FusionTable.Relabels (categoryRule ℂ Y.C) (categoryRule k (Y.overField k).C) :=
  (fieldComparison_inverse k).model_rule Y

def overComparison (Y : Model ℂ) :
    RibbonRuleComparison (fieldRoots k).symm Y.C (Y.overField k).C :=
  (fieldComparison_inverse k).comparison Y

abbrev overFieldRibbons (Y : Model ℂ) :
    RibbonStructure Y.C ≃ RibbonStructure (Y.overField k).C :=
  (Y.overComparison k).ribbons

theorem overField_rank (Y : Model ℂ) : Nat.card (SimpleClass (Y.overField k).C) = Nat.card (SimpleClass Y.C) :=
  (fieldComparison_inverse k).model_rank Y

theorem overField_dim (Y : Model ℂ) :
    fusionGlobalFPDim (C:=(Y.overField k).C) k = fusionGlobalFPDim (C:=Y.C) ℂ :=
  (fieldComparison_inverse k).model_dim Y

theorem overField_pointed (Y : Model ℂ) :
    IsPointedTensorCategory (C:=(Y.overField k).C) ↔ IsPointedTensorCategory (C:=Y.C) :=
  (fieldComparison_inverse k).model_pointed Y

variable {k} (X : Model k)

/-- A complex representative with the same fusion rule. -/
def complexRepresentative : Model ℂ := (fieldComparison_transport k).model X

theorem complexRepresentative_class :
    classOf X.complexRepresentative = fieldComparison k (classOf X) :=
  (fieldComparison_transport k).model_class X

theorem complexRepresentative_rule :
    FusionTable.Relabels (categoryRule k X.C) (categoryRule ℂ X.complexRepresentative.C) :=
  (fieldComparison_transport k).model_rule X

def complexComparison :
    RibbonRuleComparison (fieldRoots k) X.C X.complexRepresentative.C :=
  (fieldComparison_transport k).comparison X

abbrev complexRepresentativeRibbons :
    RibbonStructure X.C ≃ RibbonStructure X.complexRepresentative.C :=
  X.complexComparison.ribbons

theorem complexRepresentative_rank :
    Nat.card (SimpleClass X.complexRepresentative.C) = Nat.card (SimpleClass X.C) :=
  (fieldComparison_transport k).model_rank X

theorem complexRepresentative_dim :
    fusionGlobalFPDim (C:=X.complexRepresentative.C) ℂ = fusionGlobalFPDim (C:=X.C) k :=
  (fieldComparison_transport k).model_dim X

theorem complexRepresentative_pointed :
    IsPointedTensorCategory (C:=X.complexRepresentative.C) ↔ IsPointedTensorCategory (C:=X.C) :=
  (fieldComparison_transport k).model_pointed X

theorem tensorList_complex_class (L : List (Model k)) :
    classOf (tensorList (L.map complexRepresentative)) =
      fieldComparison k (classOf (tensorList L)) := by
  simp [List.map_map,Function.comp_def,complexRepresentative_class,map_list_sum]

theorem tensorList_complex_dim (L : List (Model k)) :
    fusionGlobalFPDim (C:=(tensorList (L.map complexRepresentative)).C) ℂ =
      fusionGlobalFPDim (C:=(tensorList L).C) k := by
  simp [tensorList_dim,List.map_map,Function.comp_def,complexRepresentative_dim]

end Model

variable {k} {X : Model k} {Y : Model ℂ}

/-- Anisotropy is detected on any corresponding representative of the same
global dimension. The ranks in this test need not be specified. -/
theorem fieldComparison_anisotropic
    (e : fieldComparison k (classOf X) = classOf Y)
    (d : fusionGlobalFPDim (C:=Y.C) ℂ = fusionGlobalFPDim (C:=X.C) k) :
    IsCompletelyAnisotropic k X.C ↔ IsCompletelyAnisotropic ℂ Y.C := by
  rw [anisotropic_iff_minimal_dimension,anisotropic_iff_minimal_dimension]
  constructor
  · intro h U u
    obtain ⟨V,v,_,m⟩ := (fieldComparison_representative k (classOf X) _ _).mp
      (show HasRepresentative _ _ _ from (e.trans u).symm ▸ U.representative)
    exact d.le.trans ((h V v.symm).trans m.le)
  intro h V v
  obtain ⟨U,u,_,m⟩ := (fieldComparison_representative k _ _ _).mpr V.representative
  rw [← v,e] at u
  exact d.ge.trans ((h U u.symm).trans m.le)

theorem Model.overField_anisotropic (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    (Y : Model ℂ) :
    IsCompletelyAnisotropic k (Y.overField k).C ↔ IsCompletelyAnisotropic ℂ Y.C :=
  fieldComparison_anisotropic (Y.overField_class k) (Y.overField_dim k).symm

theorem Model.complexRepresentative_anisotropic (X : Model k) :
    IsCompletelyAnisotropic ℂ X.complexRepresentative.C ↔ IsCompletelyAnisotropic k X.C :=
  (fieldComparison_anisotropic X.complexRepresentative_class.symm X.complexRepresentative_dim).symm

end Witt
end CatLib
