/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:25:42 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.BraidedCoordinates
public import CatLib.TensorCategory.Semisimple.SemisimpleDuality

/-! # The braided fusion category over the field of definition -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalPreadditive Semisimple AlgebraicFrame BraidedCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
  {K : IntermediateField ℚ k} {P : AlgebraicTensorCoordinates k C}

theorem Semisimple.Framed.finrank (A B : Framed K C) :
    Module.finrank K (A ⟶ B) = Module.finrank k (A.obj ⟶ B.obj) := by
  obtain ⟨e,_⟩ := (scalarExtension K C).hom A B
  exact (Module.finrank_baseChange ..).symm.trans e.finrank_eq

/-- A simple unit stays simple in the smaller category. -/
@[instance_reducible] def AlgebraicTensorCoordinates.DefinedOver.fusion
    (h : P.DefinedOver K) : FusionCategory K (Framed K C) := by
  letI := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  letI := h.monoidal
  letI := h.monoidalPreadditive
  letI := h.monoidalLinear
  letI := h.rigid
  letI : IsMultitensorCategory K (Framed K C) := {}
  letI : IsMultifusionCategory K (Framed K C) := { semisimple := Framed.semisimple K C }
  letI : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  letI : Simple (𝟙_ (Framed K C)) :=
    (Framed.semisimple K C _).simple_of_end_finrank_one K
      ((Framed.finrank _ _).trans (finrank_endomorphism_simple_eq_one k (𝟙_ C)))
  letI : IsFusionCategory K (Framed K C) := { unit_scalars := Framed.split K C _ }
  exact FusionCategory.ofExisting K _

namespace AlgebraicTensorCoordinates.BraidedOver
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {K : IntermediateField ℚ k} {P : AlgebraicTensorCoordinates k C}
    (h : P.BraidedOver K)
local notation "T" => h.toDefinedOver
include h

omit [IsAlgClosed k] in
theorem braid_hom (A B : Framed K C) :
    ((T).tensor A B).frame.DefinedOver ((T).tensor B A).frame K (β_ A.obj B.obj).hom := by
  have eq :
      ∑ i, ∑ j, (A.frame.π i ⊗ₘ B.frame.π j) ≫
        (β_ (A.frame.label i).rep (B.frame.label j).rep).hom ≫ (B.frame.ι j ⊗ₘ A.frame.ι i) =
      (β_ A.obj B.obj).hom := by
    simp_rw [← Category.assoc, braiding_naturality, Category.assoc, tensorHom_comp_tensorHom]
    simp only [← Preadditive.comp_sum, ← tensor_sum, ← sum_tensor, total, id_tensorHom_id,
      Category.comp_id]
  rw [← eq]
  refine definedOver_sum fun i => definedOver_sum fun j => ?_
  exact ((T).tensorHom (A.rational.projection i) (B.rational.projection j)).comp
    ((h.braid _ _).1.comp ((T).tensorHom (B.rational.inclusion j) (A.rational.inclusion i)))

omit [IsAlgClosed k] in
theorem braid_inv (A B : Framed K C) :
    ((T).tensor B A).frame.DefinedOver ((T).tensor A B).frame K (β_ A.obj B.obj).inv := by
  have eq :
      ∑ i, ∑ j, (B.frame.π j ⊗ₘ A.frame.π i) ≫
        (β_ (A.frame.label i).rep (B.frame.label j).rep).inv ≫ (A.frame.ι i ⊗ₘ B.frame.ι j) =
      (β_ A.obj B.obj).inv := by
    simp_rw [← Category.assoc, braiding_inv_naturality, Category.assoc, tensorHom_comp_tensorHom]
    simp only [← Preadditive.comp_sum, ← tensor_sum, ← sum_tensor, total, id_tensorHom_id,
      Category.comp_id]
  rw [← eq]
  refine definedOver_sum fun i => definedOver_sum fun j => ?_
  exact ((T).tensorHom (B.rational.projection j) (A.rational.projection i)).comp
    ((h.braid _ _).2.comp ((T).tensorHom (A.rational.inclusion i) (B.rational.inclusion j)))

/-- The braiding is the restriction of the ambient crossing. -/
@[instance_reducible] def braided : letI := (T).monoidal
    BraidedCategory (Framed K C) := by
  letI := (T).monoidal
  exact {
    braiding A B := DefinedOver.iso (β_ A.obj B.obj) (h.braid_hom A B) (h.braid_inv A B)
    braiding_naturality_left f X := Subtype.ext (braiding_naturality_left f.val X.obj)
    braiding_naturality_right X _ _ f := Subtype.ext (braiding_naturality_right X.obj f.val)
    hexagon_forward X Y Z := Subtype.ext (hexagon_forward X.obj Y.obj Z.obj)
    hexagon_reverse X Y Z := Subtype.ext (hexagon_reverse X.obj Y.obj Z.obj) }

/-- The resulting split braided fusion category. -/
@[instance_reducible] def braidedFusion : BraidedFusionCategory K (Framed K C) := by
  exact { toFusionCategory := (T).fusion, braided := h.braided }

end AlgebraicTensorCoordinates.BraidedOver
end CatLib
