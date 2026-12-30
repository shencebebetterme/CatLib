/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:02:41 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.AssociatorBasedRing
public import CatLib.FusionCategory.GoodReduction.Recoupling
public import CatLib.FusionRing.Reindex
public import CatLib.FusionRing.Table.BasedRing

/-! # Presenting a split fusion category over its ground field

The split fusion system gives the based ring, including its duality and
unit multiplicities. Its canonical slots determine a rigid form on the
specified labels, without a choice of isomorphisms with the double dual.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionMultiplicity
universe z

variable {k : Type z} [Field k] {C : Type*} [Category.{z} C] [FusionCategory k C]
    {I : Type z} [Fintype I] [DecidableEq I]

/-- A graded presentation on the canonical slots yields a rigid form
with the based ring's involution as its duality. -/
def RecouplingPresentation.ofBasedRing {A : Type*} [Ring A] (B : BasedRingData I A)
    (h : B.IsUnital) (P : (B.recouplingRules h).Presentation k C) :
    RecouplingPresentation k C := by
  exact {
    I := I
    M := Fin B.slotBound
    rules := B.recouplingRules h
    form := B.rigidFormOfPresentation h P
    equiv := P.realization
    linear := P.realization_linear
    monoidal := P.realization_monoidal }

/-- A rigid presentation over the split ground field on any finite set
of labels. The fusion system supplies the duality and vacuum coefficients. -/
def FusionCategory.splitRecouplingPresentationOn (split : IsSplit k C) (e : I ≃ SimpleClass C) :
    RecouplingPresentation k C := by
  classical
  let := AdmitsFusion.ofExisting k C
  let := Fintype.ofEquiv I e
  have fs := SimpleClass.isFusionSystem_of_split k (C := C)
    (fun X hX => TensorCategory.exists_eq_smul_id_of_surjective_algebraMap (split X).2)
  let r := Fintype.equivFin I
  have ht := FusionTable.laws_reindex fs (r.symm.trans e)
  let B := ht.basedRingData.reindex r
  have u : B.IsUnital := by
    obtain ⟨j,hj⟩ := ht.basedRingData_isFusion.2
    exact ⟨r.symm j, by rw [BasedRingData.reindex_basis, r.apply_symm_apply, hj]⟩
  have hm (a b c : I) : fusionMultiplicity k (e a).rep (e b).rep (e c).rep =
      Fintype.card {i // (B.recouplingRules u).allows a b c i} := by
    rw [B.card_slots u, BasedRingData.reindex_coeff, ht.basedRingData_coeff, Int.toNat_natCast]
    simp only [FusionTable.reindex, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact RecouplingPresentation.ofBasedRing B u
    ((B.recouplingRules u).presentationOfMultiplicities k e split hm)

/-- Every homogeneous line is sent to the representative with the given label. -/
def FusionCategory.splitRecouplingPresentationOnLineIso (split : IsSplit k C)
    (e : I ≃ SimpleClass C) (i : I) :
    (splitRecouplingPresentationOn split e).equiv.functor.obj (GradedVec.line k i) ≅ (e i).rep :=
  SimpleClass.gradedEquivalenceLineIso e split (IsMultifusionCategory.semisimple (k := k)) i

/-- A rigid presentation over the split ground field, with a finite index
type in the same universe as the scalar field. -/
def FusionCategory.splitRecouplingPresentation (split : IsSplit k C) :
    RecouplingPresentation k C := by
  classical
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  exact splitRecouplingPresentationOn split
    (Equiv.ulift.{z}.trans (Fintype.equivFin (SimpleClass C)).symm)

end CatLib
