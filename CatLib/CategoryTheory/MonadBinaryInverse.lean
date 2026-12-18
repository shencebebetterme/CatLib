/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:19:18 +08:00
-/
module

public import CatLib.CategoryTheory.MonadFreeTest

/-! # Inverting a family of comparisons by its free transpose

The two equations on the transpose are the mates of the binary antipode
equations when the parameter functors are given by tensoring.
-/

@[expose] public section
namespace CatLib.MonadAlgebras.CarrierMap
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] {T : Monad C}
    {A B : C ⥤ D} (p : CarrierMap T A B)

def comparison (X : C) := A.map (T.η.app X) ≫ p.app (T.free.obj X)

@[reassoc]
theorem comparison_action (M : T.Algebra) :
    p.comparison M.A ≫ B.map M.a = p.app M := by
  have h : p.app (T.free.obj M.A) ≫ B.map M.a = A.map M.a ≫ p.app M :=
    (p.natural (action M)).symm
  rw [comparison,assoc,h,← A.map_comp_assoc,M.unit]
  simp

@[ext]
structure Binary where
  app (X : C) : B.obj X ⟶ A.obj (T.obj X)
  natural {X Y : C} (f : X ⟶ Y) : B.map f ≫ app Y = app X ≫ A.map (T.map f)
  evaluation (X : C) :
    p.comparison X ≫ app (T.obj X) ≫ A.map (T.μ.app X) = A.map (T.η.app X)
  coevaluation (X : C) : app X ≫ p.app (T.free.obj X) = B.map (T.η.app X)

namespace Binary
variable {p} (s : p.Binary)

def inverse (M : T.Algebra) := s.app M.A ≫ A.map M.a

theorem inverse_app (M : T.Algebra) : s.inverse M ≫ p.app M = 𝟙 _ := by
  have h : A.map M.a ≫ p.app M = p.app (T.free.obj M.A) ≫ B.map M.a := p.natural (action M)
  rw [inverse,assoc,h,← assoc,s.coevaluation,← B.map_comp,M.unit]
  simp

theorem app_inverse (M : T.Algebra) : p.app M ≫ s.inverse M = 𝟙 _ := by
  rw [inverse,← p.comparison_action M,assoc,← assoc (B.map _),s.natural,assoc,
    ← A.map_comp,← M.assoc,A.map_comp,← assoc _ (A.map (T.μ.app _)),
    ← assoc _ (_ ≫ A.map (T.μ.app _))]
  erw [s.evaluation,← A.map_comp,M.unit]
  simp

include s in
theorem invertible (M : T.Algebra) : IsIso (p.app M) :=
  ⟨s.inverse M,s.app_inverse M,s.inverse_app M⟩

end Binary

noncomputable def binary [∀ M, IsIso (p.app M)] : p.Binary where
  app X := B.map (T.η.app X) ≫ inv (p.app (T.free.obj X))
  natural {X Y} f := by
    have h : B.map (T.map f) ≫ inv (p.app (T.free.obj Y)) =
        inv (p.app (T.free.obj X)) ≫ A.map (T.map f) := p.inverse_natural (T.free.map f)
    rw [← B.map_comp_assoc,T.unit_naturality C f,B.map_comp,assoc,h,assoc]
  evaluation X := by
    have h : inv (p.app (T.free.obj (T.obj X))) ≫ A.map (T.μ.app X) =
        B.map (T.μ.app X) ≫ inv (p.app (T.free.obj X)) :=
      (p.inverse_natural (action (T.free.obj X))).symm
    rw [comparison,assoc,assoc,h,← B.map_comp_assoc,T.left_unit]
    simp
  coevaluation X := by simp

instance : Subsingleton p.Binary where
  allEq s t := by
    ext X
    have := s.invertible (T.free.obj X)
    exact (cancel_mono (p.app (T.free.obj X))).mp ((s.coevaluation X).trans (t.coevaluation X).symm)

end CatLib.MonadAlgebras.CarrierMap
