/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 16:41:21 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.Perfect
public import CatLib.TensorCategory.RelativeModular.Invertible
public import CatLib.TensorCategory.Distinguished.ModularRadford
public import CatLib.TensorCategory.Center.Finite
public import Mathlib.CategoryTheory.Adjunction.Opposites

/-! # Relative modular objects with arbitrary base field and unit -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeModular
open CategoryTheory MonoidalCategory Category Limits Radford Functor
set_option backward.isDefEq.respectTransparency false
section
variable {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [RigidCategory C] [MonoidalCategory D] [RigidCategory D]
  {F : C ⥤ D} [F.Monoidal] {L I : D ⥤ C} (l : L ⊣ F) (a : F ⊣ I)

def dualInduction :
    (rightDualEquivalence D).leftOp.functor ⋙ I ≅
      L.op ⋙ (rightDualEquivalence C).leftOp.functor :=
  NatIso.ofComponents (fun x => asIso (flipMap l a x.unop))
    (fun f => flip_natural l a f.unop)

include l a in
/-- Lemma 4.3 (1)–(3) for arbitrary rigid categories. -/
theorem towers :
    L.IsRightAdjoint ↔ I.IsLeftAdjoint := by
  constructor
  · intro h
    let e := (rightDualEquivalence D).leftOp
    let t := dualInduction l a
    let i : e.inverse ⋙ L.op ⋙ (rightDualEquivalence C).leftOp.functor ≅ I :=
      isoWhiskerLeft _ t.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
        isoWhiskerRight e.counitIso I ≪≫ I.leftUnitor
    exact (Adjunction.ofIsLeftAdjoint _ |>.ofNatIsoLeft i).isLeftAdjoint
  · intro h
    obtain ⟨X,p⟩ := (exists_iff l a).mpr h
    obtain ⟨_,_,⟨j⟩,_⟩ := four_twists l a p
    exact ((a.comp (tensorRightAdjunction X (Xᘁ))).ofNatIsoRight j).isRightAdjoint

end

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D]
    {F : C ⥤ D} [F.Monoidal] [F.Additive] [F.Linear k]
    {L I : D ⥤ C} (l : L ⊣ F) (a : F ⊣ I)
local notation "U" => modular k C
local notation "V" => modular k D

include l a

/-- Theorem 4.8 in the generality of Definition 2.4. -/
theorem general_formula {X : D} (h : IsRelative L I X) :
    IsTensorInvertible X ∧ Nonempty (X ≅ (Vᘁ : D) ⊗ F.obj U) ∧
      Nonempty (X ≅ F.obj U ⊗ (Vᘁ : D)) := by
  let := l.isRightAdjoint
  exact formula_of_pairings k l a (modularPair k C) (modularPair k D)
    (modular_invertible k C) (modular_invertible k D) h

theorem general_frobenius [I.IsLeftAdjoint] :
    Nonempty (L ≅ I) ↔ Nonempty (F.obj U ≅ V) := by
  obtain ⟨X,h⟩ := (exists_iff l a).mpr inferInstance
  obtain ⟨_,_,⟨e⟩⟩ := general_formula k l a h
  obtain ⟨_,_⟩ := (modular_invertible k D).pairing_isIso (Vᘁ)
  rw [frobenius_iff l h]
  constructor
  · rintro ⟨i⟩
    exact ⟨(ρ_ _).symm ≪≫ whiskerLeftIso _ (asIso (ε_ V (Vᘁ))).symm ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (e.symm ≪≫ i) V ≪≫ λ_ _⟩
  · rintro ⟨i⟩
    exact ⟨e ≪≫ whiskerRightIso i _ ≪≫ (asIso (η_ V (Vᘁ))).symm⟩

end CatLib.RelativeModular
