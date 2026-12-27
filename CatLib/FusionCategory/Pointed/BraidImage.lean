/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:00:06 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.Braid.Finiteness
public import CatLib.FusionCategory.Pointed.GroupTheoreticalPresentation
public import CatLib.TensorCategory.Braided.Twist
public import CatLib.CategoryTheory.Monoidal.PointedEquivalence
public import CatLib.FusionCategory.Resize

/-! # Property F for group-theoretical braided fusion categories -/

@[expose] public section
noncomputable section
namespace CatLib.IsGroupTheoreticalFusion
open CategoryTheory MonoidalCategory ArtinBraid
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {k : Type u} [Field k] [IsAlgClosed k]
  {C : Type v} [Category.{w} C] [FusionCategory k C]

/-- Property F of the center only uses the pointed Morita partner. -/
theorem center_propertyF (gt : IsGroupTheoreticalFusion k C) : PropertyF (Center C) := by
  obtain ⟨P,pt,centers⟩ := gt
  obtain ⟨D,cat,fc,R,lin,⟨mon⟩⟩ := FusionCategory.exists_standard_model k P.carrier
  let := PointedFusionCategory.ofExisting k D ((pointed_iff_of_monoidal_equivalence R).mp pt)
  obtain ⟨G,group,finite,ω,h,F,_,⟨tensor⟩⟩ :=
    PointedFusionCategory.exists_twistedGradedEquivalence (C := D) k
  let := Fintype.ofFinite G
  obtain ⟨E⟩ := centers.nonempty_linearBraidedEquivalence
  let := E.braided
  apply PropertyF.of_faithful E.equiv.functor
  apply PropertyF.of_faithful (FusionCenter.mapEquivalence R.functor)
  let := F.inverseMonoidal
  exact PropertyF.of_faithful (FusionCenter.mapEquivalence F.inverse) (TwistedBraid.propertyF h)

/-- Etingof–Rowell–Witherspoon, Corollary 4.4. -/
theorem propertyF [BraidedCategory C] (gt : IsGroupTheoreticalFusion k C) : PropertyF C := by
  let : (Center.ofBraided C).Faithful := centerOfBraidedFullyFaithful.faithful
  exact PropertyF.of_faithful (Center.ofBraided C) gt.center_propertyF

end CatLib.IsGroupTheoreticalFusion
