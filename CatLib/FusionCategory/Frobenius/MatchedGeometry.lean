/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:23:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PeriodMatching
public import CatLib.FusionCategory.Frobenius.OrderedRigidity

/-! # Ordered boundary detection and homogeneous period matching -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Sphere
open CategoryTheory MonoidalCategory Limits ArtinBraid DeligneTensorProduct ColoredBraid
open DualBlock FullFiber BraidPadding FusionCenter groupCohomology
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory reverseProductBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M] [Fintype (SimpleClass M)]
    (r : RibbonStructure M) {n : ℕ} (w : Fin n → SimpleClass M)
local notation "Q" => color ℂ (ofFusion ℂ M M)
local notation "F" => SimpleClass.rep (C := M)
local notation "N" => ribbonTwistLevel r

open Boundary

/-- A period criterion on the ordered diagonal system. Along each
four-point slice the period is compared only modulo its two fixed
spaces. The comparison uses a single content throughout. -/
def MatchedGeometry : Prop :=
  ∃ (C : Type) (_ : SmallCategory C) (_ : FusionCategory ℂ C) (_ : BraidedCategory C)
    (e : FusionProduct ℂ M M ≌ C) (_ : e.functor.Linear ℂ)
    (_ : e.functor.Braided) (_ : e.inverse.Braided)
    (p : PivotalStructure C) (D : Clutching (Ordered N)) (l : ℕ),
  ∀ (n : ℕ) (w : Fin n → SimpleClass M), (∀ i, l ≤ content w i) →
    (pull (coefficients M r w) (orderedMap N w)).ρ.IsSemisimpleRepresentation ∧
    Detects D (orderedMap N w) (coefficients M r w) ∧
    Dilation.Matching (modelColors Q e (Fintype.equivFin (SimpleClass M)).symm) p
      (pulledTwist e.inverse (reverseProductTwist ℂ M r))
      (content w ∘ (Fintype.equivFin (SimpleClass M)).symm)
      (onDiagonal M r w) D (orderedMap N w)

theorem ordered_of_matching (h : MatchedGeometry M r) :
    Geometry M r ∧ OrderedSemisimple M r := by
  obtain ⟨C,cat,fus,br,e,hl,hb,hi,p,D,l,data⟩ := h
  refine ⟨⟨C,cat,fus,br,e,hl,hb,hi,p,D,l,?_⟩,⟨l,fun n w hw => (data n w hw).1⟩⟩
  intro n w _ hw
  obtain ⟨ss,det,matchings⟩ := data n w hw
  exact ⟨det,Dilation.hasPeriods_of_matching _ _ _ _ _ _ _ (ribbonTwistLevel_pos r)
    det ss matchings⟩

end CatLib.Frobenius.Sphere

namespace CatLib.Frobenius.Palcoux
open CategoryTheory Sphere

def PeriodMatching : Prop :=
  ∀ (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M]
    [Fintype (SimpleClass M)] (r : RibbonStructure M), r.IsModular ℂ →
      MatchedGeometry M r

theorem orderedGeometry_of_matching (h : PeriodMatching) : OrderedGeometry :=
  fun M _ _ _ r hr => ordered_of_matching M r (h M r hr)

theorem central_bounds_of_matching (eg : ConfigurationIntegrality) (h : PeriodMatching) :
    AllCentralBounds :=
  central_bounds_of_geometry eg (orderedGeometry_of_matching h)

end CatLib.Frobenius.Palcoux
