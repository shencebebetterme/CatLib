/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:48:59 +08:00
-/
import CatLib.Models.WZW.TracePairing

open CatLib CatLib.WZW CategoryTheory MonoidalCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable (t : DynkinType) (k : ℕ)

example :
    ∃ (_ : CStarCategory (W t k)) (_ : CStarCategory (AlcoveQuotient t k)),
      Unitary.PreservesDagger (alcoveComparison t k) ∧
      (∀ X Y : AlcoveQuotient t k, ∀ f : X ⟶ Y, f ≠ 0 → ∃ a : ℝ, 0 < a ∧
        (RibbonCategory.ribbon (C := W t k)).toBraidingTwist.toPivotal.rightTrace
          ((alcoveComparison t k).map (f ≫ dagger f)) = (a : ℂ) • 𝟙 (𝟙_ (W t k))) := by
  obtain ⟨c,d,h,_,_,_,_,p⟩ := alcoveComparison_exists_dagger t k
  exact ⟨c,d,h,fun X Y => (p X Y).2⟩

example :
    ∃ (P : ObjectPresentation.{0,0,1,0} ℂ (AlcoveQuotient t k))
      (_ : CStarCategory P.Obj) (_ : BraidedCategory P.Obj) (s : RibbonStructure P.Obj),
      s.IsModular ℂ ∧
      (∀ {X Y U V : P.Obj} (f : X ⟶ Y) (g : U ⟶ V), dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g) ∧
      (∀ X Y : P.Obj, IsUnitaryIso (β_ X Y)) ∧
      (∀ X : P.Obj, IsUnitaryIso (λ_ X) ∧ IsUnitaryIso (ρ_ X) ∧ IsUnitaryIso (s.θ.app X)) := by
  obtain ⟨P,c,b,_,s,_,_,m,a,h,l,r,u,_⟩ := alcoveQuotient_hasBinaryDagger t k
  exact ⟨P,c,b,s,m.mpr (alcoveQuotient_modular t k).modular,a,h,fun X => ⟨l X,r X,u X⟩⟩

example : (RibbonCategory.ribbon (C := W t k)).HasStrictLeftDagger :=
  quantumModel_hasStrictLeftDagger t k

example : (RibbonCategory.ribbon (C := AlcoveQuotient t 0)).HasStrictLeftDagger :=
  alcoveQuotient_hasStrictLeftDagger t 0

#print axioms CStarCategory.exists_normalized_metric
#print axioms FusionCenter.PositiveRibbon.hasBinaryDagger
#print axioms FusionCenter.PositiveRibbon.hasStrictLeftDagger
#print axioms quantumModel_exists_dagger_forms_positive
#print axioms alcoveComparison_exists_dagger
#print axioms quantumModel_hasBinaryDagger
#print axioms alcoveQuotient_hasBinaryDagger
#print axioms quantumModel_hasStrictLeftDagger
#print axioms alcoveQuotient_hasStrictLeftDagger
