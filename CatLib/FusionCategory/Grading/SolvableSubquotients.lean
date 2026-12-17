/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:58:40 +08:00
-/
module

public import CatLib.FusionCategory.Grading.SolvableExtension

/-! # Solvable fusion categories under restriction and quotients

Apply the diagonal construction of 9.7.9 to a cyclically nilpotent
Morita partner. Each layer of its tower descends to the diagonal
block by quotienting the degrees by the degrees of the unit.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory BlockMorita
open scoped CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C]
    {D : Type w} [Category.{v} D] [FusionCategory k D]

/-- Morita closure with arbitrary universes for both categories. -/
theorem HaveEquivalentCenters.solvable {B : Type*} [Category* B] [FusionCategory k B]
    (centers : HaveEquivalentCenters k B D) (h : IsSolvableFusion k D) :
    IsSolvableFusion k B := by
  obtain ⟨P,nil,z⟩ := h
  exact solvable_of_cyclicPartner nil (centers.trans z)

namespace IsSolvableFusion

/-- The source of a full tensor functor into a solvable
category is solvable. -/
theorem of_full [FusionCategory k C] (h : IsSolvableFusion k D)
    (F : C ⥤ D) [F.Additive] [F.Monoidal] [F.Linear k] [F.Full] :
    IsSolvableFusion k C := by
  let := isTensorFunctor_of_fusion k F
  obtain ⟨P,nil,centers⟩ := h
  obtain ⟨B,_,_,L,_,_,_,dom,U,_,p,z⟩ := centers.exists_restricted_diagonal F
  let := blockFusion k p
  exact solvable_of_cyclicPartner
    (TensorConstituents.cyclic_diagonal k p L dom nil) z

/-- A fusion subcategory of a solvable category is
solvable. -/
theorem subcategory (h : IsSolvableFusion k D)
    [Fintype (SimpleClass D)] (S : ClosedSimpleClasses k D) :
    letI := S.fusionCategory
    IsSolvableFusion k S.Category := by
  let := S.fusionCategory
  exact h.of_full S.property.ι

/-- Each diagonal in a multifusion quotient of a solvable
category is solvable. -/
theorem quotient_diagonal [MultifusionCategory k C] {U : C} [Simple U]
    (h : IsSolvableFusion k D) (p : Retract U (𝟙_ C))
    (F : D ⥤ C) [F.Additive] [F.Monoidal] [IsTensorFunctor k F] (dom : IsDominant F) :
    letI := blockFusion k p
    IsSolvableFusion k (Block p p) := by
  let := blockFusion k p
  obtain ⟨P,nil,centers⟩ := h
  obtain ⟨B,_,_,L,_,_,_,d,V,_,q,z⟩ := centers.exists_quotient_diagonal p F dom
  let := blockFusion k q
  exact solvable_of_cyclicPartner
    (TensorConstituents.cyclic_diagonal k q L d nil) z

end IsSolvableFusion
end CatLib
