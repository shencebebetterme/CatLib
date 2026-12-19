/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:47:19 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.EilenbergMoore.Triple

/-! # Reassociation of Eilenberg–Moore tensor products -/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalEM
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Limits
variable {C : Type*} [Category* C] [MonoidalCategory C] {T : Monad C} [IsMonoidalMonad T]
set_option maxHeartbeats 500000
variable [HasReflexiveCoequalizers C] [Monad.PreservesColimitOfIsReflexivePair T.toFunctor]
attribute [local instance] has preserves
variable [Polyad.TensorExact C]
attribute [local instance] Polyad.TensorExact.left Polyad.TensorExact.right
set_option backward.isDefEq.respectTransparency false

variable (A B D : T.Algebra)

def forward := (toLeft A B D (right_triple A B D)).lift.choose

def backward := (toRight A B D (left_triple A B D)).lift.choose

@[reassoc] theorem forward_eq :
    (q A B ▷ D.A) ≫ q (prod A B) D ≫ (forward A B D).f =
      (α_ A.A B.A D.A).hom ≫ (A.A ◁ q B D) ≫ q A (prod B D) :=
  (toLeft A B D (right_triple A B D)).lift.choose_spec

@[reassoc] theorem backward_eq :
    (A.A ◁ q B D) ≫ q A (prod B D) ≫ (backward A B D).f =
      (α_ A.A B.A D.A).inv ≫ (q A B ▷ D.A) ≫ q (prod A B) D :=
  (toRight A B D (left_triple A B D)).lift.choose_spec

variable [∀ X Y : C, IsSplitEpi (μ T.toFunctor X Y)]

section
omit [Polyad.TensorExact C]

def reduce : T.obj (A.A ⊗ B.A) ⟶ A.A ⊗ B.A :=
  section_ (μ T.toFunctor A.A B.A) ≫ (A.a ⊗ₘ B.a)

theorem reduce_q : reduce A B ≫ q A B = (π A B).f := by
  rw [reduce,assoc,universal,IsSplitEpi.id_assoc,extend_q]

instance q_epi : Epi (q A B) := by
  let := (presentation A B).epi
  exact epi_of_epi_fac (reduce_q A B)

theorem map_epi (F : C ⥤ C) [Monad.PreservesColimitOfIsReflexivePair F] :
    Epi (F.map (q A B)) := by
  let := ((presentation A B).map F).epi
  exact epi_of_epi_fac ((F.map_comp _ _).symm.trans (congrArg F.map (reduce_q A B)))
end

instance whisker_epi (X : C) : Epi (q A B ▷ X) := map_epi A B (tensorRight X)

instance epi_whisker (X : C) : Epi (X ◁ q A B) := map_epi A B (tensorLeft X)

def associator : prod (prod A B) D ≅ prod A (prod B D) where
  hom := forward A B D
  inv := backward A B D
  hom_inv_id := by
    apply hom_ext
    apply (cancel_epi (q A B ▷ D.A)).mp
    rw [Monad.Algebra.comp_f,forward_eq_assoc,backward_eq,Iso.hom_inv_id_assoc,
      Monad.Algebra.id_f,comp_id]
  inv_hom_id := by
    apply hom_ext
    apply (cancel_epi (A.A ◁ q B D)).mp
    rw [Monad.Algebra.comp_f,backward_eq_assoc,forward_eq,Iso.inv_hom_id_assoc,
      Monad.Algebra.id_f,comp_id]

end CatLib.MonoidalEM
