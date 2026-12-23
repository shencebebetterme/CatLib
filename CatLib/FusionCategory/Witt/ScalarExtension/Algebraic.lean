/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 12:39:07 +08:00
-/
module

public import CatLib.FusionCategory.Witt.ScalarExtension.Embedding
public import CatLib.FusionCategory.Frobenius.BraidedFieldEntries

/-! # Descent of nondegenerate braided fusion categories to algebraic numbers -/

@[expose] public section
noncomputable section
namespace CatLib.Witt.ChangeField
open CategoryTheory MonoidalCategory DeligneTensorProduct ScalarExtension
open scoped Classical ScalarExtension TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
attribute [local instance] Abelian.hasFiniteBiproducts


open Semisimple AlgebraicFrame
variable {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
local notation "A" => algebraicClosure ℚ L

/-- Tensor coordinates with algebraic entries also give algebraic
braiding matrices. Finiteness of the set of braidings controls their orbits. -/
theorem algebraic {C : Type 1} [Category.{0} C] [BraidedFusionCategory L C]
    (P : AlgebraicTensorCoordinates L C) : P.BraidedOver (A) := by
  have := FiniteAbelianCategory.finite_simples (k:=L) (C:=C)
  obtain ⟨T,h⟩ := P.eventually_definedOver.exists
  let := numberField_fieldOfScalars T
  refine ⟨⟨P.unit.defined_id,fun i j => (P.binary i j).defined_id,?_,?_,?_⟩,?_⟩
  · intro i j t
    have a := P.assoc (simple L i) (simple L j) (simple L t)
    exact ⟨a,a.inv⟩
  · intro i
    have a := P.left (simple L i)
    exact ⟨a,a.inv⟩
  · intro i
    have a := P.right (simple L i)
    exact ⟨a,a.inv⟩
  · intro i j
    have a : ((simple L i).tensor P.binary (simple L j)).Defined
        ((simple L j).tensor P.binary (simple L i)) (β_ i.rep j.rep).hom :=
      Frobenius.BraidedField.crossing_defined h (Framed.simple _ C i) (Framed.simple _ C j)
    exact ⟨a,a.inv⟩

instance closed (L : Type) [Field L] [CharZero L] [IsAlgClosed L] :
    IsAlgClosed (algebraicClosure ℚ L) := IsAlgClosure.isAlgClosed ℚ

omit [CharZero L] in
theorem reflect {K : Type} [Field K] [IsAlgClosed K]
    {B C : Type 1} [Category.{0} B] [Category.{0} C] [BraidedFusionCategory K B]
    [BraidedFusionCategory L C] (a : BraidedBaseChange K L B C)
    (nd : IsMugerNondegenerate C) : IsMugerNondegenerate B := by
  apply (isMugerNondegenerate_iff K).mpr
  intro i h
  let U := a.F.obj i.rep
  let : Simple U := IsFiniteSemisimple.simple_of_end_finrank_one L
    (IsMultifusionCategory.semisimple (k:=L) U)
    ((a.finrank i.rep i.rep).symm.trans (by simp [simpleClass_hom_finrank]))
  let j := SimpleClass.of U
  have e : j.rep ≅ a.F.obj i.rep := SimpleClass.repOfIso U
  have t : braidedCentralizer (⊤ : ObjectProperty C) j.rep := by
    intro V _
    exact (a.centralizes e (a.F.objObjPreimageIso V).symm).mpr
      ((transparent_iff_simple K i.rep).mpr h _ trivial)
  have u := unitClass_of_isSumOfTensorUnits L j ((congrFun nd _).mp t)
  have f := (Linear.homCongr K (fusionUnitClassRepIso K) (Iso.refl i.rep)).finrank_eq.trans
    ((a.unit_multiplicity e).symm.trans
      (Linear.homCongr L (fusionUnitClassRepIso L).symm (Iso.refl j.rep)).finrank_eq)
  by_contra ne
  rw [simpleClass_hom_finrank,simpleClass_hom_finrank,ite_eq_right (Ne.symm ne),
    ite_eq_left u.symm] at f
  contradiction

attribute [local instance] extended ScalarExtension.linear

/-- The comparison with an algebraic model includes the tensor
equivalence after extension, together with the induced Witt equality. -/
theorem form (Y : Model L) :
    ∃ X : Model (A), Nonempty (LinearBraidedEquivalence L (model L X).C Y.C) := by
  obtain ⟨P⟩ := MultifusionCategory.exists_algebraic_coordinates L Y.C
  have h := algebraic P
  let B := Framed (A) Y.C
  let := FiniteAbelianCategory.finite_simples (k:=L) (C:=Y.C)
  let := h.braidedFusion
  let := h.toDefinedOver.forgetMonoidal
  let J := Framed.forget (A) Y.C
  let s := Framed.scalarExtension (A) Y.C
  let : J.EssSurj := s.essSurj
  let : J.Braided := {
    braided := fun V W => by
      change 𝟙 _ ≫ (β_ V.obj W.obj).hom = (β_ _ _).hom ≫ 𝟙 _
      rw [Category.id_comp,Category.comp_id] }
  let t : Realizes (A) L J :=
    { hom := fun U V => (s.hom U V).choose
      map := fun {U V} => (s.hom U V).choose_spec }
  let a : BraidedBaseChange (A) L B Y.C :=
    { field := algebraMap (A) L, F := J
      map_smul := s.map_smul
      finrank := Framed.finrank }
  have nd := reflect a Y.nd
  let X := ofCategory (A) B nd
  let := extended L X
  let E := comparison L (B:=(model L X).C) (C:=Y.C) t.lift
  exact ⟨X,⟨E⟩⟩

end CatLib.Witt.ChangeField
