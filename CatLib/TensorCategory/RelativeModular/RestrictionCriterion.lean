/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:51:03 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.RestrictionTensor
public import CatLib.TensorCategory.RelativeModular.Dominant

/-! # The Frobenius criterion for an internal Hopf algebra extension -/

@[expose] public section
noncomputable section
namespace CatLib.CentralHopf
open CategoryTheory MonoidalCategory Category Limits Bimonad RightModules Augmented Radford
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open RelativeModular
attribute [local instance 2000] RightRigidCategory.rightDual

section
variable {C : Type*} [Category* C] [MonoidalCategory C]
    {A B : C} [MonObj A] [MonObj B] (f : B ⟶ A) [IsMonHom f]

def restrictCharacterIso (χ : Mon.mk A ⟶ Mon.trivial C) (X : C) :
    (restrictScalars f).obj ((restrictCharacter _ χ).obj X) ≅
      (restrictCharacter (Mon.mk B) (Mon.Hom.mk f ≫ χ)).obj X :=
  Monad.Algebra.isoMk (Iso.refl X) (by
    change 𝟙 X ▷ B ≫ ((restrictCharacter (Mon.mk B) (Mon.Hom.mk f ≫ χ)).obj X).a =
      (X ◁ f ≫ ((restrictCharacter _ χ).obj X).a) ≫ 𝟙 X
    erw [id_whiskerRight,id_comp,comp_id,restrictCharacter_action,restrictCharacter_action,
      ← whiskerLeft_comp_assoc]
    rfl)

theorem cancel_duals [RigidCategory C] {D I J : C} (h : IsTensorInvertible D) :
    Nonempty (D ⊗ (Iᘁ : C) ≅ D ⊗ (Jᘁ : C)) ↔ Nonempty (I ≅ J) := by
  let := h.isEquivalence_tensorLeft
  let E := (rightDualEquivalence C).functor
  constructor
  · rintro ⟨e⟩
    let j : (Iᘁ : C) ≅ (Jᘁ : C) := (tensorLeft D).preimageIso e
    exact ⟨E.preimageIso j.symm.op⟩
  · rintro ⟨e⟩
    exact ⟨D ◁ᵢ (E.mapIso e.symm).unop⟩
end

section
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
    {A B : C} [MonObj A] [MonObj B] [ComonObj A] [ComonObj B]
    (a : Data A) (b : Data B) (f : B ⟶ A) [IsMonHom f] [IsComonHom f]
    (w : ∀ X : C, X ◁ f ≫ (a.s X).hom = (b.s X).hom ≫ f ▷ X)
    [Mono f] {I J : C} (d : Integral a.augmentation I) (e : Integral b.augmentation J)
    {χ : Mon.mk A ⟶ Mon.trivial C} {ψ : Mon.mk B ⟶ Mon.trivial C}
    (x : d.Character χ) (y : e.Character ψ)

include w x y in
theorem restriction_iff :
    Frobenius (restrictScalars f) ↔ Nonempty (I ≅ J) ∧ f ≫ χ.hom = ψ.hom := by
  let := a.modules k
  let := b.modules k
  let : (restrictScalars f).Monoidal := (restrictionCore a b f w).toMonoidal
  obtain ⟨lim,col⟩ := restriction_exact f
  obtain ⟨u⟩ := a.formula_of_character k d x
  obtain ⟨v⟩ := b.formula_of_character k e y
  let h := modular_invertible k C
  let t := h.tensor ((b.integral_invertible k e).dual (Jᘁ))
  have eq : f ≫ χ.hom = ψ.hom ↔ (Mon.Hom.mk f : Mon.mk B ⟶ Mon.mk A) ≫ χ = ψ :=
    ⟨fun p => Mon.Hom.ext p,fun p => congrArg Mon.Hom.hom p⟩
  rw [dominant_frobenius k _ (restriction_dominant f),eq,← cancel_duals h,
    ← character_iso_iff _ _ t]
  let j := (restrictScalars f).mapIso u ≪≫ restrictCharacterIso f χ _
  exact ⟨fun ⟨q⟩ => ⟨j.symm ≪≫ q ≪≫ v⟩, fun ⟨q⟩ => ⟨j ≪≫ q ≪≫ v.symm⟩⟩

end

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
    [BraidedCategory C] {A B : C} [HopfObj A] [HopfObj B]
    (f : B ⟶ A) [IsBimonHom f] [Mono f]

/-- Theorem 5.5 for arbitrary choices of integrals and modular functions. -/
theorem braided_restriction_iff {I J : C} (d : Integral (braided A).augmentation I)
    (e : Integral (braided B).augmentation J)
    {χ : Mon.mk A ⟶ Mon.trivial C} {ψ : Mon.mk B ⟶ Mon.trivial C}
    (x : d.Character χ) (y : e.Character ψ) :
    Frobenius (restrictScalars f) ↔ Nonempty (I ≅ J) ∧ f ≫ χ.hom = ψ.hom :=
  restriction_iff k (braided A) (braided B) f
    (fun X => BraidedCategory.braiding_naturality_right X f) d e x y

/-- Construct all the data for Theorem 5.5 from the inclusion alone. -/
theorem braided_extension :
    ∃ (I J : C) (d : Integral (braided A).augmentation I)
      (e : Integral (braided B).augmentation J)
      (χ : Mon.mk A ⟶ Mon.trivial C) (ψ : Mon.mk B ⟶ Mon.trivial C),
      d.Character χ ∧ e.Character ψ ∧
      (Frobenius (restrictScalars f) ↔ Nonempty (I ≅ J) ∧ f ≫ χ.hom = ψ.hom) := by
  obtain ⟨I,d,χ,_,x,_⟩ := (braided A).formula k
  obtain ⟨J,e,ψ,_,y,_⟩ := (braided B).formula k
  exact ⟨I,J,d,e,χ,ψ,x,y,braided_restriction_iff k f d e x y⟩

end CatLib.CentralHopf
