/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:44:13 +08:00
-/
module

public import CatLib.FusionCategory.Grading.NilpotentExtension

/-! # Weakly group-theoretical fusion categories under restriction and quotients

Apply the diagonal construction of 9.7.9 to a nilpotent Morita partner.
That partner need not be pointed. The adjoint series on any diagonal of
a quotient terminates by transport of the simple constituents.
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
theorem HaveEquivalentCenters.weaklyGroupTheoretical {B : Type*} [Category* B] [FusionCategory k B]
    (centers : HaveEquivalentCenters k B D) (h : IsWeaklyGroupTheoreticalFusion k D) :
    IsWeaklyGroupTheoreticalFusion k B := by
  obtain ⟨P,nil,z⟩ := h
  exact weaklyGroupTheoretical_of_nilpotentPartner nil (centers.trans z)

namespace IsWeaklyGroupTheoreticalFusion

/-- The source of a full tensor functor into a weakly group-theoretical
category is weakly group-theoretical. -/
theorem of_full [FusionCategory k C] (h : IsWeaklyGroupTheoreticalFusion k D)
    (F : C ⥤ D) [F.Additive] [F.Monoidal] [F.Linear k] [F.Full] :
    IsWeaklyGroupTheoreticalFusion k C := by
  let := isTensorFunctor_of_fusion k F
  obtain ⟨P,nil,centers⟩ := h
  obtain ⟨B,_,_,L,_,_,_,dom,U,_,p,z⟩ := centers.exists_restricted_diagonal F
  let := blockFusion k p
  exact weaklyGroupTheoretical_of_nilpotentPartner
    (TensorConstituents.nilpotent_diagonal k p L dom nil) z

/-- A fusion subcategory of a weakly group-theoretical category is
weakly group-theoretical. -/
theorem subcategory (h : IsWeaklyGroupTheoreticalFusion k D)
    [Fintype (SimpleClass D)] (S : ClosedSimpleClasses k D) :
    letI := S.fusionCategory
    IsWeaklyGroupTheoreticalFusion k S.Category := by
  let := S.fusionCategory
  exact h.of_full S.property.ι

/-- Each diagonal in a multifusion quotient of a weakly group-theoretical
category is weakly group-theoretical. -/
theorem quotient_diagonal [MultifusionCategory k C] {U : C} [Simple U]
    (h : IsWeaklyGroupTheoreticalFusion k D) (p : Retract U (𝟙_ C))
    (F : D ⥤ C) [F.Additive] [F.Monoidal] [IsTensorFunctor k F] (dom : IsDominant F) :
    letI := blockFusion k p
    IsWeaklyGroupTheoreticalFusion k (Block p p) := by
  let := blockFusion k p
  obtain ⟨P,nil,centers⟩ := h
  obtain ⟨B,_,_,L,_,_,_,d,V,_,q,z⟩ := centers.exists_quotient_diagonal p F dom
  let := blockFusion k q
  exact weaklyGroupTheoretical_of_nilpotentPartner
    (TensorConstituents.nilpotent_diagonal k q L d nil) z

end IsWeaklyGroupTheoreticalFusion
end CatLib
