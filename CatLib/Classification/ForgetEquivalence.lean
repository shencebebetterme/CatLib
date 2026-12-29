/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:34:37 +08:00
-/
module

public import CatLib.Classification.RuleClasses
public import CatLib.FusionCategory.Grothendieck.ForgetRealization
public import CatLib.TensorCategory.Ribbon.UniquePivot

/-! # When forgetting structure preserves equivalence classes

The induced bijections are the actual forgetful maps. Existence is
required on each realization, while reflection only asks for some
compatible equivalence between any two lifts.
-/

@[expose] public section
noncomputable section

theorem Function.Bijective.natCard_fiber {X Y : Type*} {f : X → Y}
    (hf : Function.Bijective f) (y : Y) : Nat.card {x // f x = y} = 1 := by
  obtain ⟨x,hx⟩ := hf.surjective y
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun a b => Subtype.ext (hf.injective (a.property.trans b.property.symm))⟩,⟨⟨x,hx⟩⟩⟩

namespace CatLib.FusionTable
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
universe u v w

variable (k : Type w) [Field k] {n : ℕ} {t : FusionTable n} {unit dual} (h : t.Laws unit dual)

/-- A braidable tensor rule with no extra identifications after forgetting
the braiding. The forward map is `forgetBraiding`. -/
def BraidedRealization.forgetEquiv
    (lift : ∀ P : Realization.{u,v,w} k h, Nonempty (BraidedCategory P.C))
    (reflect : ∀ P Q : BraidedRealization.{u,v,w} k h,
      TensorCategory.IsTensorEquivalent k P.C Q.C →
        TensorCategory.IsBraidedEquivalent k P.C Q.C) :
    Quotient (braidedSetoid.{u,v,w} k h) ≃ Quotient (Realization.tensorSetoid.{u,v,w} k h) :=
  quotientEquivOfCover _ _ toRealization
    (fun P Q => (braidedSetoid_iff P Q).trans
      ((Iff.intro (fun b => b.isTensorEquivalent) (reflect P Q)).trans
        (Realization.tensorSetoid_iff _ _).symm))
    (fun P => ⟨.mk P (braiding := (lift P).some),(Realization.tensorSetoid k h).refl P⟩)

/-- Liftability plus reflection of ribbon equivalence. The forward map
is `forgetRibbon`. -/
def RibbonRealization.forgetEquiv
    (lift : ∀ P : BraidedRealization.{u,v,w} k h, Nonempty (RibbonStructure P.C))
    (reflect : ∀ P Q : RibbonRealization.{u,v,w} k h,
      TensorCategory.IsBraidedEquivalent k P.C Q.C →
        TensorCategory.IsRibbonEquivalent k P.ribbon.θ Q.ribbon.θ) :
    Quotient (ribbonSetoid.{u,v,w} k h) ≃ Quotient (BraidedRealization.braidedSetoid.{u,v,w} k h) :=
  quotientEquivOfCover _ _ toBraidedRealization
    (fun P Q => ⟨fun ⟨E,_⟩ => ⟨E⟩,fun m =>
      (ribbonSetoid_iff _ _).mpr (reflect P Q ((BraidedRealization.braidedSetoid_iff _ _).mp m))⟩)
    (fun P => ⟨⟨P,(lift P).some⟩,(BraidedRealization.braidedSetoid k h).refl P⟩)

/-- Uniqueness of a pivot makes every braided equivalence twist-preserving. -/
def RibbonRealization.forgetEquivOfUniquePivot
    (lift : ∀ P : BraidedRealization.{u,v,w} k h, Nonempty (RibbonStructure P.C))
    (pivot : ∀ P : Realization.{u,v,w} k h, Subsingleton (PivotalStructure P.C)) :
    Quotient (ribbonSetoid.{u,v,w} k h) ≃ Quotient (BraidedRealization.braidedSetoid.{u,v,w} k h) :=
  forgetEquiv k h lift fun P Q =>
    letI := pivot P.toRealization
    (P.ribbon.ribbon_iff_braided_of_unique_pivot k Q.ribbon).mpr

end CatLib.FusionTable
