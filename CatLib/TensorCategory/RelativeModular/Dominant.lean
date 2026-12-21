/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:46:05 +08:00
-/
module

public import CatLib.TensorCategory.Dominance.Projectives
public import CatLib.TensorCategory.RelativeModular.General

/-! # The Frobenius criterion for dominant tensor functors -/

@[expose] public section
namespace CatLib.RelativeModular
open CategoryTheory Limits Radford

def Frobenius {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) : Prop :=
  ∃ G : D ⥤ C, Nonempty (G ⊣ F) ∧ Nonempty (F ⊣ G)

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D]
    (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]

theorem dominant_frobenius (dom : IsDominant F) :
    Frobenius F ↔ Nonempty (F.obj (modular k C) ≅ modular k D) := by
  have further {I : D ⥤ C} (a : F ⊣ I) : I.IsLeftAdjoint := by
    let := a.right_adjoint_additive
    let := ModuleAdjunction.rightAdjoint_kLinear k a
    let := (right_exact_iff k a).mpr (ProjectiveLifting.preserves k F dom)
    exact FiniteRightAdjoint.isLeftAdjoint k I
  constructor
  · rintro ⟨G,⟨l⟩,⟨a⟩⟩
    let := further a
    exact (general_frobenius k l a).mp ⟨Iso.refl G⟩
  · intro h
    let := FiniteRightAdjoint.isLeftAdjoint k F
    let := FiniteLeftAdjoint.isRightAdjoint k F
    let l := Adjunction.ofIsRightAdjoint F
    let a := Adjunction.ofIsLeftAdjoint F
    let := further a
    obtain ⟨e⟩ := (general_frobenius k l a).mpr h
    exact ⟨_,⟨l⟩,⟨a.ofNatIsoRight e.symm⟩⟩

end CatLib.RelativeModular
