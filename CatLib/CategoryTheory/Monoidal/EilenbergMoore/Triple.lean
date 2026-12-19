/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:46:25 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.EilenbergMoore.Descent
public import Mathlib.CategoryTheory.Monad.Coequalizer

/-! # Trilinear maps and the two iterated products -/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalEM
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Limits
variable {C : Type*} [Category* C] [MonoidalCategory C] {T : Monad C} [IsMonoidalMonad T]
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

variable (A B D E : T.Algebra)

def TriL (f : (A.A ⊗ B.A) ⊗ D.A ⟶ E.A) : Prop :=
  ((A.a ⊗ₘ B.a) ⊗ₘ D.a) ≫ f =
    (μ T.toFunctor A.A B.A ▷ T.obj D.A) ≫ μ T.toFunctor (A.A ⊗ B.A) D.A ≫ T.map f ≫ E.a

def TriR (f : A.A ⊗ (B.A ⊗ D.A) ⟶ E.A) : Prop :=
  (A.a ⊗ₘ (B.a ⊗ₘ D.a)) ≫ f =
    (T.obj A.A ◁ μ T.toFunctor B.A D.A) ≫ μ T.toFunctor A.A (B.A ⊗ D.A) ≫ T.map f ≫ E.a

omit [MonoidalCategory C] [IsMonoidalMonad T] in
theorem beck :
    ReflexiveQuotient (Monad.FreeCoequalizer.topMap A).f
      (Monad.FreeCoequalizer.bottomMap A).f (Monad.FreeCoequalizer.π A).f := by
  refine ⟨pair T.forget (Monad.FreeCoequalizer.topMap A)
    (Monad.FreeCoequalizer.bottomMap A), A.assoc.symm, ⟨?_⟩⟩
  exact Monad.beckCoequalizer A

variable [HasReflexiveCoequalizers C] [Monad.PreservesColimitOfIsReflexivePair T.toFunctor]
attribute [local instance] has preserves
variable [Polyad.TensorExact C]
attribute [local instance] Polyad.TensorExact.left Polyad.TensorExact.right

variable {A B D E}

theorem TriL.lift {f : (A.A ⊗ B.A) ⊗ D.A ⟶ E.A} (h : TriL A B D E f) :
    ∃ u : prod (prod A B) D ⟶ E, (q A B ▷ D.A) ≫ q (prod A B) D ≫ u.f = f := by
  obtain ⟨g,hg,eg⟩ := generators (D := E) (presentation A B) (beck D) f (by
    erw [gen_top,gen_bot,Monad.FreeCoequalizer.topMap_f,Monad.FreeCoequalizer.bottomMap_f,
      ← T.η.naturality D.a,T.left_unit, tensorHom_id,← tensorHom_comp_tensorHom,assoc,
      ← assoc (T.η.app _ ⊗ₘ T.η.app _),IsMonoidalMonad.unit_tensor,gen]
    exact h)
  refine ⟨desc hg,?_⟩
  rw [fac]
  erw [Monad.FreeCoequalizer.π_f,D.unit,tensorHom_id] at eg
  exact eg

theorem TriR.lift {f : A.A ⊗ (B.A ⊗ D.A) ⟶ E.A} (h : TriR A B D E f) :
    ∃ u : prod A (prod B D) ⟶ E, (A.A ◁ q B D) ≫ q A (prod B D) ≫ u.f = f := by
  obtain ⟨g,hg,eg⟩ := generators (D := E) (beck A) (presentation B D) f (by
    erw [gen_top,gen_bot,Monad.FreeCoequalizer.topMap_f,Monad.FreeCoequalizer.bottomMap_f,
      ← T.η.naturality A.a,T.left_unit,id_tensorHom,← tensorHom_comp_tensorHom,assoc,
      ← assoc (T.η.app _ ⊗ₘ T.η.app _),IsMonoidalMonad.unit_tensor,gen]
    exact h)
  refine ⟨desc hg,?_⟩
  rw [fac]
  erw [Monad.FreeCoequalizer.π_f,A.unit,id_tensorHom] at eg
  exact eg


section
omit [Polyad.TensorExact C]
variable (A B D)

theorem left_triple :
    TriL A B D (prod (prod A B) D) ((q A B ▷ D.A) ≫ q (prod A B) D) := by
  unfold TriL
  rw [tensorHom_comp_whiskerRight_assoc,universal,
    ← whiskerRight_comp_tensorHom_assoc,← whiskerRight_comp_tensorHom_assoc,
    universal,μ_natural_left_assoc,T.map_comp,assoc]

theorem right_triple :
    TriR A B D (prod A (prod B D)) ((A.A ◁ q B D) ≫ q A (prod B D)) := by
  unfold TriR
  rw [tensorHom_comp_whiskerLeft_assoc,universal,
    ← whiskerLeft_comp_tensorHom_assoc,← whiskerLeft_comp_tensorHom_assoc,
    universal,μ_natural_right_assoc,T.map_comp,assoc]

omit [HasReflexiveCoequalizers C] [Monad.PreservesColimitOfIsReflexivePair T.toFunctor] in
theorem toLeft {f : A.A ⊗ (B.A ⊗ D.A) ⟶ E.A} (h : TriR A B D E f) :
    TriL A B D E ((α_ A.A B.A D.A).hom ≫ f) := by
  unfold TriL
  rw [associator_naturality_assoc,h,T.map_comp,assoc,Functor.LaxMonoidal.associativity_assoc]

omit [HasReflexiveCoequalizers C] [Monad.PreservesColimitOfIsReflexivePair T.toFunctor] in
theorem toRight {f : (A.A ⊗ B.A) ⊗ D.A ⟶ E.A} (h : TriL A B D E f) :
    TriR A B D E ((α_ A.A B.A D.A).inv ≫ f) := by
  unfold TriR
  rw [associator_inv_naturality_assoc,h,T.map_comp,assoc,Functor.LaxMonoidal.associativity_inv_assoc]

end

end CatLib.MonoidalEM
