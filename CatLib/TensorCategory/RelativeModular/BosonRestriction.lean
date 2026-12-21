/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:53:08 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.RestrictionCriterion
public import CatLib.TensorCategory.RelativeModular.BosonFormula

/-! # Frobenius extensions after bosonization -/

@[expose] public section
noncomputable section
namespace CatLib.CentralHopf.Bosonization
open CategoryTheory MonoidalCategory Category Limits Bimonad RightModules Augmented Radford
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open MonoidalOpposite RelativeModular
open scoped HopfObj

section
variable {C : Type*} [Category* C] [MonoidalCategory C]
    {A B : Center C} [HopfObj A] [HopfObj B] (f : B ⟶ A) [IsBimonHom f]

/-- The map giving restriction on left modules in the base category. -/
def baseMap : mop (carrier B) ⟶ mop (carrier A) := f.f.mop

instance : IsMonHom (baseMap f) where
  one_hom := Quiver.Hom.unmop_inj (congrArg Center.Hom.f (IsMonHom.one_hom f))
  mul_hom := Quiver.Hom.unmop_inj (congrArg Center.Hom.f (IsMonHom.mul_hom f))

instance : IsComonHom (baseMap f) where
  hom_counit := Quiver.Hom.unmop_inj (congrArg Center.Hom.f (IsComonHom.hom_counit f))
  hom_comul := Quiver.Hom.unmop_inj (congrArg Center.Hom.f (IsComonHom.hom_comul f))

omit [IsBimonHom f] in
theorem slide (X : Cᴹᵒᵖ) :
    X ◁ baseMap f ≫ ((data A).s X).hom = ((data B).s X).hom ≫ baseMap f ▷ X :=
  Quiver.Hom.unmop_inj (f.comm X.unmop)

omit [IsBimonHom f] in
theorem character_restriction (χ : Character A) (ψ : Character B) :
    baseMap f ≫ (forgetCharacter χ).hom = (forgetCharacter ψ).hom ↔
      f ≫ χ.hom.unmop = ψ.hom.unmop := by
  refine ⟨fun h => (Center.forget C).map_injective (congrArg Quiver.Hom.unmop h),
    fun h => Quiver.Hom.unmop_inj (congrArg Center.Hom.f h)⟩

end

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
    {A B : Center C} [HopfObj A] [HopfObj B] (f : B ⟶ A) [IsBimonHom f] [Mono f]

theorem restriction_of_left {I J : Center C}
    (d : Integral (leftData A).augmentation (mop I))
    (e : Integral (leftData B).augmentation (mop J))
    {χ : Character A} {ψ : Character B} (x : d.Character χ) (y : e.Character ψ) :
    Frobenius (restrictScalars (baseMap f)) ↔
      Nonempty (I.1 ≅ J.1) ∧ f ≫ χ.hom.unmop = ψ.hom.unmop := by
  let := CentralEnd.finiteMultitensor k C
  let := FiniteMultitensorCategory.reverseTensor k C
  have : Mono f.f := (Center.forget C).map_mono f
  have : Mono (baseMap f) := (mopEquiv C).functor.map_mono f.f
  rw [restriction_iff k (data A) (data B) (baseMap f) (slide f)
    (underlying k d) (underlying k e) (underlying_character k d x) (underlying_character k e y),
    character_restriction]
  exact and_congr ⟨fun ⟨u⟩ => ⟨u.unmop⟩,fun ⟨u⟩ => ⟨u.mop⟩⟩ Iff.rfl

/-- Corollary 6.3. The integral objects are compared after forgetting,
and the modular functions are compared in the center. -/
theorem restriction {I J : Center C} (d : Integral (braided A).augmentation I)
    (e : Integral (braided B).augmentation J)
    {χ : Mon.mk A ⟶ Mon.trivial (Center C)} {ψ : Mon.mk B ⟶ Mon.trivial (Center C)}
    (x : d.Character χ) (y : e.Character ψ) :
    Frobenius (restrictScalars (baseMap f)) ↔ Nonempty (I.1 ≅ J.1) ∧ f ≫ χ.hom = ψ.hom := by
  let := CentralEnd.finiteMultitensor k C
  let := antipode_iso k A
  let := antipode_iso k B
  rw [restriction_of_left k f (leftIntegral d) (leftIntegral e)
    (left_character d x) (left_character e y)]
  change (Nonempty (I.1 ≅ J.1) ∧ f ≫ 𝒮[A] ≫ χ.hom = 𝒮[B] ≫ ψ.hom) ↔ _
  rw [← assoc,HopfObj.hom_antipode,assoc,cancel_epi]

/-- Construct all witnesses from a Hopf algebra extension in the center. -/
theorem extension_criterion :
    ∃ (I J : Center C) (d : Integral (braided A).augmentation I)
      (e : Integral (braided B).augmentation J)
      (χ : Mon.mk A ⟶ Mon.trivial (Center C)) (ψ : Mon.mk B ⟶ Mon.trivial (Center C)),
      d.Character χ ∧ e.Character ψ ∧
      (Frobenius (restrictScalars (baseMap f)) ↔ Nonempty (I.1 ≅ J.1) ∧ f ≫ χ.hom = ψ.hom) := by
  let := CentralEnd.finiteMultitensor k C
  obtain ⟨I,d,χ,_,x,_⟩ := (braided A).formula k
  obtain ⟨J,e,ψ,_,y,_⟩ := (braided B).formula k
  exact ⟨I,J,d,e,χ,ψ,x,y,restriction k f d e x y⟩

end CatLib.CentralHopf.Bosonization
