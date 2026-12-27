/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:50:05 +08:00
-/
module

public import CatLib.FusionCategory.Braid.MaximalRecovery
public import CatLib.FusionCategory.Braid.IntegralDescent
public import CatLib.FusionCategory.Grading.CenterTowers
public import CatLib.FusionCategory.Grading.NilpotentExtension

/-! # Property F for weakly group-theoretical braided fusion categories -/

@[expose] public section
noncomputable section
namespace CatLib.IsWeaklyGroupTheoreticalFusion
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open ArtinBraid FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid FusionCategory.center
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

theorem integral_nondegenerate {D : Type (u+1)} [Category.{u} D] [BraidedFusionCategory k D]
    (h : IsWeaklyGroupTheoreticalFusion k D) (int : IsIntegralFusion (C := D) k)
    (nd : IsMugerNondegenerate D) : PropertyF D := by
  let := SimpleClass.fintype k D
  obtain ⟨G,_,_,j,bound⟩ := ClosedSimpleClasses.exists_maximal_representation (k := k) (C := D)
  let := j.ff.full
  let := j.ff.faithful
  exact Deequivariantization.propertyF j.F int h nd bound

/-- The center version needs no braiding on the input category. -/
theorem center_propertyF {C : Type*} [Category* C] [FusionCategory k C]
    (h : IsWeaklyGroupTheoreticalFusion k C) : PropertyF (Center C) := by
  obtain ⟨P,nil,⟨E,⟨braid⟩,_⟩⟩ := h
  obtain ⟨B,cat,fc,R,lin,⟨mon⟩⟩ := FusionCategory.exists_standard_model k P.carrier
  apply PropertyF.of_faithful E.functor
  apply PropertyF.of_faithful (mapEquivalence R.functor)
  have weak : IsWeaklyGroupTheoreticalFusion k B :=
    ⟨⟨B⟩, nil.of_equivalence (k := k) R, HaveEquivalentCenters.refl k B⟩
  apply DiagonalBraid.weak_reduction weak
  intro D c f weak int
  let := BraidedFusionCategory.ofExisting k (Center D)
  apply integral_nondegenerate weak.center _ (isMugerNondegenerate_center k)
  intro X
  let F := Center.forget D
  rw [← fusionFPDim_map k F (fun V W => (Functor.Monoidal.μIso F V W).symm)
    (Functor.Monoidal.εIso F).symm X]
  exact int _

/-- Green–Nikshych, Theorem 7.2. All braid group representations
associated to objects of a weakly group-theoretical braided fusion
category have finite image. -/
theorem propertyF {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    (h : IsWeaklyGroupTheoreticalFusion k C) : PropertyF C := by
  let : (Center.ofBraided C).Faithful := centerOfBraidedFullyFaithful.faithful
  exact PropertyF.of_faithful (Center.ofBraided C) h.center_propertyF

end CatLib.IsWeaklyGroupTheoreticalFusion
