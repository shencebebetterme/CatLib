/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:41:00 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.Adjoints
public import CatLib.TensorCategory.Distinguished.DoubleAdjoint
public import CatLib.TensorCategory.Distinguished.Invertible
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence

/-! # The relative modular object as a quotient of modular objects -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeModular
open CategoryTheory MonoidalCategory Category Limits TensorFunctor
open Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
section
variable {D : Type*} [Category* D] [MonoidalCategory D] [RigidCategory D]
  {U V X : D}

/-- Solve the two tensor-product equations for the inverse factor. -/
theorem solve (hu : IsTensorInvertible U) (hv : IsTensorInvertible V)
    (e : (Xᘁ : D) ⊗ U ≅ V) (d : U ⊗ (Xᘁ : D) ≅ V) :
    IsTensorInvertible X ∧ Nonempty (X ≅ (Vᘁ : D) ⊗ U) ∧ Nonempty (X ≅ U ⊗ (Vᘁ : D)) := by
  obtain ⟨_,_⟩ := hu.pairing_isIso (Uᘁ)
  obtain ⟨_,_⟩ := hv.pairing_isIso (Vᘁ)
  let r : V ⊗ (Uᘁ : D) ≅ (Xᘁ : D) :=
    whiskerRightIso e.symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (asIso (η_ U (Uᘁ))).symm ≪≫ ρ_ _
  have hi := (hv.tensor (hu.dual (Uᘁ))).of_iso r
  obtain ⟨_,_⟩ := hi.pairing_isIso_of_second X
  have hx : IsTensorInvertible X := isTensorInvertible_of_pairing X (Xᘁ)
  let t : X ⊗ V ≅ U := whiskerLeftIso _ e.symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (asIso (η_ X (Xᘁ))).symm _ ≪≫ λ_ _
  let w : V ⊗ X ≅ U := whiskerRightIso d.symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (asIso (ε_ X (Xᘁ))) ≪≫ ρ_ _
  exact ⟨hx, ⟨(λ_ _).symm ≪≫ whiskerRightIso (asIso (ε_ V (Vᘁ))).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ w⟩, ⟨(ρ_ _).symm ≪≫ whiskerLeftIso _ (asIso (η_ V (Vᘁ))) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso t _⟩⟩
end

section
variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D]
    {F : C ⥤ D} [F.Monoidal] [F.Additive] [F.Linear k]
    {L I : D ⥤ C} (l : L ⊣ F) (a : F ⊣ I)
variable [F.PreservesMonomorphisms] {U : C} {V X : D}

include a l in
/-- A version over any field given the two perfect projective pairings. -/
theorem formula_of_pairings (c : Radford.Pairing k U) (d : Radford.Pairing k V)
    (hu : IsTensorInvertible U) (hv : IsTensorInvertible V) (h : IsRelative L I X) :
    IsTensorInvertible X ∧ Nonempty (X ≅ (Vᘁ : D) ⊗ F.obj U) ∧
      Nonempty (X ≅ F.obj U ⊗ (Vᘁ : D)) := by
  obtain ⟨e⟩ := h
  let b := further l e
  obtain ⟨w⟩ := doubleRight_distinguished k a b c d
  let i := atUnit (F := F) (Xᘁ)
  exact solve (hu.map F) hv
    (whiskerRightIso i.symm _ ≪≫ (leftTensor a b).app U ≪≫ w) w

end

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    {F : C ⥤ D} [F.Monoidal] [F.Additive] [F.Linear k]
    {L I : D ⥤ C} (l : L ⊣ F) (a : F ⊣ I)
variable [F.PreservesMonomorphisms] {U : C} {V X : D}
variable [IsAlgClosed k] (hu : IsDistinguishedObject U) (hv : IsDistinguishedObject V)
include a l hu hv

/-- Theorem 4.8 and Proposition 4.7(2). CatLib's distinguished object is
the top of the projective with unit socle, i.e. the paper's α. -/
theorem formula (h : IsRelative L I X) :
    IsTensorInvertible X ∧ Nonempty (X ≅ (Vᘁ : D) ⊗ F.obj U) ∧
      Nonempty (X ≅ F.obj U ⊗ (Vᘁ : D)) :=
  formula_of_pairings k l a (Radford.pairing k hu) (Radford.pairing k hv)
    (hu.isTensorInvertible k) (hv.isTensorInvertible k) h

/-- A perfect tensor functor is Frobenius precisely when it preserves the
modular object. -/
theorem frobenius [I.IsLeftAdjoint] : Nonempty (L ≅ I) ↔ Nonempty (F.obj U ≅ V) := by
  obtain ⟨X,h⟩ := (exists_iff l a).mpr inferInstance
  obtain ⟨_,_,⟨e⟩⟩ := formula k l a hu hv h
  obtain ⟨_,_⟩ := (hv.isTensorInvertible k).pairing_isIso (Vᘁ)
  rw [frobenius_iff l h]
  constructor
  · rintro ⟨i⟩
    exact ⟨(ρ_ _).symm ≪≫ whiskerLeftIso _ (asIso (ε_ V (Vᘁ))).symm ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (e.symm ≪≫ i) V ≪≫ λ_ _⟩
  · rintro ⟨i⟩
    exact ⟨e ≪≫ whiskerRightIso i _ ≪≫ (asIso (η_ V (Vᘁ))).symm⟩

end CatLib.RelativeModular
