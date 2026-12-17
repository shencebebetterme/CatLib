/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:33:51 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.RestrictedDual
public import CatLib.FusionCategory.Pointed.SizedWitness
public import CatLib.TensorCategory.RightExactTensorFunctor
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing

/-! # Fusion subcategories of group-theoretical categories (EGNO 9.7.9(i))

Restrict a pointed Morita presentation along the given embedding. The
resulting multifusion quotient of the pointed partner has pointed
diagonal blocks. Its diagonal center comparison identifies the required
Morita partner, without any assumption on the restricted module category.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits BlockMorita
open scoped CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false

namespace HaveEquivalentCenters
variable {k : Type*} [Field k] {C D P : Type*} [Category* C] [Category* D] [Category* P]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D] [FiniteTensorCategory k P]

/-- A linear braided equivalence of centers gives the center criterion. -/
theorem ofLinear (e : LinearBraidedEquivalence k (Center C) (Center D)) :
    HaveEquivalentCenters k C D := by
  refine ⟨e.equiv, ⟨e.braided⟩, ?_⟩
  intro X Y a f g t eq
  have ht : t = a • f + g := Center.ext _ _ eq
  rw [ht, e.equiv.functor.map_add, e.equiv.functor.map_smul]
  rfl

/-- Symmetry of the center criterion, independently of the universes. -/
theorem symm (h : HaveEquivalentCenters k C D) : HaveEquivalentCenters k D C :=
  ofLinear h.nonempty_linearBraidedEquivalence.some.symm

/-- Composition of center comparisons, independently of the universes. -/
theorem trans (h : HaveEquivalentCenters k C D) (e : HaveEquivalentCenters k D P) :
    HaveEquivalentCenters k C P :=
  ofLinear (h.nonempty_linearBraidedEquivalence.some.trans e.nonempty_linearBraidedEquivalence.some)

end HaveEquivalentCenters

universe u v w
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [FusionCategory k C]
    {D : Type w} [Category.{v} D] [FusionCategory k D]

omit [IsAlgClosed k] [CharZero k] in
/-- Between fusion categories, an additive linear strong monoidal functor
automatically satisfies the exactness and faithfulness conditions. -/
theorem isTensorFunctor_of_fusion (k : Type*) [Field k] {A B : Type*} [Category* A]
    [Category* B] [FusionCategory k A] [FusionCategory k B] (F : A ⥤ B)
    [F.Additive] [F.Monoidal] [F.Linear k] : IsTensorFunctor k F := by
  let : Simple (𝟙_ A) := FusionCategory.simpleUnit k
  let : Simple (𝟙_ B) := FusionCategory.simpleUnit k
  let (X : A) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) X
  let : PreservesFiniteColimits F := (exact_of_all_projective F).2
  exact isTensorFunctor_of_rightExactMonoidal k F (Simple.not_isZero _)

/-- EGNO 9.7.9(i) for an arbitrary full linear tensor functor. -/
theorem IsGroupTheoreticalFusion.of_full (h : IsGroupTheoreticalFusion k D)
    (F : C ⥤ D) [F.Additive] [F.Monoidal] [F.Linear k] [F.Full] :
    IsGroupTheoreticalFusion k C := by
  let := isTensorFunctor_of_fusion k F
  obtain ⟨P,pt,centers⟩ := h
  obtain ⟨B,_,_,L,_,_,_,dom,U,_,p,comparison⟩ := centers.exists_restricted_diagonal F
  let := blockFusion k p
  exact groupTheoretical_of_pointedPartner (pointed_of_dominant_pointed k p L dom pt) comparison

/-- Every full fusion subcategory of a group-theoretical category is
group-theoretical. -/
theorem IsGroupTheoreticalFusion.subcategory (h : IsGroupTheoreticalFusion k D)
    [Fintype (SimpleClass D)] (S : ClosedSimpleClasses k D) :
    letI := S.fusionCategory
    IsGroupTheoreticalFusion k S.Category := by
  let := S.fusionCategory
  exact h.of_full S.property.ι

end CatLib
