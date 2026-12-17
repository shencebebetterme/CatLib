/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:27:12 +08:00
-/
module

public import CatLib.CategoryTheory.Monad.ExtendAlongFree

/-! # The adjunction for an augmented monad

A right action of T on the identity is a monad augmentation. Restricting
along it is right adjoint to extension by coequalizers.
-/

@[expose] public section
noncomputable section
namespace CatLib.FunctorMonadAction
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] {T : Monad C} (s : FunctorMonadAction T (𝟭 C))

/-- Every object receives its canonical action through the augmentation. -/
def restrict : C ⥤ T.Algebra where
  obj X := {
    A := X
    a := s.act.app X
    unit := s.unit X
    assoc := (s.assoc X).trans (s.act.naturality (s.act.app X)).symm }
  map f := ⟨f, s.act.naturality f⟩

variable [HasCoequalizers C]

/-- Maps out of extension correspond to module maps to a restricted object. -/
def augmentationHomEquiv (M : T.Algebra) (X : C) :
    (s.extension.obj M ⟶ X) ≃ (M ⟶ s.restrict.obj X) where
  toFun f := ⟨s.quotient M ≫ f, by
    change T.map (s.quotient M ≫ f) ≫ s.act.app X = M.a ≫ s.quotient M ≫ f
    exact (s.act.naturality (s.quotient M ≫ f)).trans ((s.balance_assoc M f).symm)⟩
  invFun f := coequalizer.desc f.f (by
    change M.a ≫ f.f = s.act.app M.A ≫ f.f
    exact f.h.symm.trans (s.act.naturality f.f))
  left_inv f := (cancel_epi (s.quotient M)).mp (coequalizer.π_desc ..)
  right_inv f := Monad.Algebra.Hom.ext (coequalizer.π_desc ..)

/-- Extension and restriction for an augmented monad. -/
def augmentationAdjunction : s.extension ⊣ s.restrict :=
  Adjunction.mkOfHomEquiv {
    homEquiv := s.augmentationHomEquiv
    homEquiv_naturality_left_symm f g := by
      apply (cancel_epi (s.quotient _)).mp
      change s.quotient _ ≫ coequalizer.desc _ _ = s.quotient _ ≫ s.map f ≫ coequalizer.desc _ _
      erw [coequalizer.π_desc, s.quotient_map_assoc, coequalizer.π_desc]
      rfl
    homEquiv_naturality_right f g := Monad.Algebra.Hom.ext (Category.assoc ..).symm }

/-- The unit of the adjunction is the universal quotient of the carrier. -/
theorem augmentationAdjunction_unit (M : T.Algebra) :
    (s.augmentationAdjunction.unit.app M).f = s.quotient M := Category.comp_id _

end CatLib.FunctorMonadAction

