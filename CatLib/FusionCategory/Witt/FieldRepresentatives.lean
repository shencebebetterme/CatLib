/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:50:14 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.FieldKernel
public import CatLib.FusionCategory.Witt.MinimalDimension
public import CatLib.FusionCategory.Witt.TensorList

/-! # Ranks and dimensions of Witt representatives under change of scalars

Simultaneous change of field on representatives keeps both rank and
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

section
variable [Algebra K L] [Algebra K M] (f : Comparison K L M) (g : Comparison K M L)

theorem Comparison.representative {x : WittGroup L} {r : ℕ} {d : ℝ}
    (h : HasRepresentative x r d) : HasRepresentative (f.equiv x) r d := by
  obtain ⟨X,rfl,c,t⟩ := h
  obtain ⟨Y,⟨e⟩,m,s⟩ := f.ordinary X
  exact ⟨Y,s.symm,(Nat.card_congr e.labels.symm).trans c,m.trans t⟩

theorem Comparison.representative_iff (e : g.equiv = f.equiv.symm)
    (x : WittGroup L) (r : ℕ) (d : ℝ) :
    HasRepresentative (f.equiv x) r d ↔ HasRepresentative x r d := by
  refine ⟨fun h => ?_,f.representative⟩
  have q := g.representative h
  rwa [e,f.equiv.symm_apply_apply] at q

end

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]

/-- One scalar comparison preserves all representative ranks and dimensions
and identifies the entire Ising subgroup. -/
theorem exists_field_comparison :
    ∃ t : WittGroup k ≃+ WittGroup ℂ,
      (∀ x r d, HasRepresentative (t x) r d ↔ HasRepresentative x r d) ∧
      (isingSubgroup k).map t.toAddMonoidHom = isingSubgroup ℂ := by
  obtain ⟨K,b,c,d,⟨e⟩⟩ := BraidedBaseChange.exists_small_field k
  let := (BraidedBaseChange.scalarMap e).toAlgebra
  let j : algebraicClosure ℚ k →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let := (j.toRingHom.comp e.toRingHom).toAlgebra
  let f (X : Model k) : SmallForm K X := (SmallForm.exists_form e rfl X).some
  let a := SmallForm.down f e rfl
  let t : Comparison K K ℂ := SuperWitt.Realization.ordinaryComparison
  let u : Comparison K ℂ K := SuperWitt.Realization.ordinaryComparison
  refine ⟨a.equiv.trans t.equiv,fun x r d => ?_,?_⟩
  · exact (t.representative_iff u rfl _ r d).trans
      (a.representative_iff (SmallForm.up f e rfl) rfl x r d)
  change (isingSubgroup k).map (t.equiv.toAddMonoidHom.comp (SmallForm.hom f)) = _
  rw [← AddSubgroup.map_map,SuperWitt.map_ising_of_descent f e rfl]
  exact ChangeField.map_isingSubgroup K K ℂ

/-- The comparison depends on a choice of embedding of the algebraic scalars. -/
def fieldComparison : WittGroup k ≃+ WittGroup ℂ := (exists_field_comparison k).choose

theorem fieldComparison_representative (x : WittGroup k) (r : ℕ) (d : ℝ) :
    HasRepresentative (fieldComparison k x) r d ↔ HasRepresentative x r d :=
  (exists_field_comparison k).choose_spec.1 x r d

theorem fieldComparison_ising :
    (isingSubgroup k).map (fieldComparison k).toAddMonoidHom = isingSubgroup ℂ :=
  (exists_field_comparison k).choose_spec.2

theorem fieldComparison_nonpointed (x : WittGroup k) (r : ℕ) :
    (∃ Y : Model ℂ, (Nat.card (SimpleClass Y.C) = r ∧
      ¬ IsPointedTensorCategory (C:=Y.C)) ∧ classOf Y = fieldComparison k x) ↔
    (∃ X : Model k, (Nat.card (SimpleClass X.C) = r ∧
      ¬ IsPointedTensorCategory (C:=X.C)) ∧ classOf X = x) := by
  rw [nonpointed_rank_iff,nonpointed_rank_iff]
  simp_rw [fieldComparison_representative]

namespace Model
variable {k} (X : Model k)

/-- A complex representative with the same global dimension and rank. -/
def complexRepresentative : Model ℂ :=
  ((fieldComparison_representative k _ _ _).mpr X.representative).choose

theorem complexRepresentative_class :
    classOf X.complexRepresentative = fieldComparison k (classOf X) :=
  ((fieldComparison_representative k _ _ _).mpr X.representative).choose_spec.1

theorem complexRepresentative_rank :
    Nat.card (SimpleClass X.complexRepresentative.C) = Nat.card (SimpleClass X.C) :=
  ((fieldComparison_representative k _ _ _).mpr X.representative).choose_spec.2.1

theorem complexRepresentative_dim :
    fusionGlobalFPDim (C:=X.complexRepresentative.C) ℂ = fusionGlobalFPDim (C:=X.C) k :=
  ((fieldComparison_representative k _ _ _).mpr X.representative).choose_spec.2.2

theorem complexRepresentative_pointed :
    IsPointedTensorCategory (C:=X.complexRepresentative.C) ↔ IsPointedTensorCategory (C:=X.C) := by
  rw [pointed_iff_nat_card,pointed_iff_nat_card,complexRepresentative_dim,complexRepresentative_rank]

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

end Witt
end CatLib
