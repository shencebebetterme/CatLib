/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:21:43 +08:00
-/
module

public import CatLib.CategoryTheory.ParametricLifting
public import CatLib.CategoryTheory.Monoidal.Bimonad.Fusion

/-! # Hopf monads on closed categories

Bruguières, Lack and Virelizier, Theorem 3.6. Left and right refer to
the internal Hom, so a left internal Hom is right adjoint to tensoring
on the right.
-/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open MonadAlgebras
variable {T : Monad C} [IsBimonad T]

variable (T)

def leftLift (M : T.Algebra) : Lifting T T (tensorRight M.A) where
  cell :=
    { app X := (leftOperator X M).f
      naturality X Y f := by
        change T.map (f ▷ M.A) ≫ δ T.toFunctor Y M.A ≫ T.obj Y ◁ M.a =
          (δ T.toFunctor X M.A ≫ T.obj X ◁ M.a) ≫ T.map f ▷ M.A
        rw [← δ_natural_left_assoc,Category.assoc,whisker_exchange] }
  unit X := leftOperator_unit X M
  mul X := by
    change T.μ.app _ ≫ (leftOperator X M).f =
      T.map (leftOperator X M).f ≫ (δ T.toFunctor _ _ ≫ T.obj (T.obj X) ◁ M.a) ≫
        T.μ.app X ▷ M.A
    rw [Category.assoc,← tensorHom_def']
    exact (leftOperator X M).h.symm

def leftTensor : ParametricLifting T (tensoringRight C) where
  lift := leftLift T
  natural f X := (leftFamily T X).natural f

def leftTensorIso (M : T.Algebra) :
    ((leftTensor T).lift M).functor ≅ tensorRight M :=
  NatIso.ofComponents (fun N => Monad.Algebra.isoMk (Iso.refl _) (by
    change T.map (𝟙 _) ≫ (δ T.toFunctor N.A M.A ≫ (N.a ⊗ₘ M.a)) =
      ((δ T.toFunctor _ _ ≫ T.obj N.A ◁ M.a) ≫ N.a ▷ M.A) ≫ 𝟙 _
    simp [tensorHom_def'])) (by
      intro X Y f
      apply T.forget.map_injective
      change f.f ▷ M.A ≫ 𝟙 _ = 𝟙 _ ≫ f.f ▷ M.A
      simp)

theorem left_invertible_iff : (leftTensor T).Invertible ↔ LeftFusionInvertible T := by
  rw [leftFusion_iff]
  constructor
  · intro h X M
    have := h M
    let _ : IsIso (leftOperator X M).f :=
      inferInstanceAs (IsIso (((leftTensor T).lift M).cell.app X))
    exact T.algebra_iso_of_iso _
  · intro h M
    let _ (X : C) : IsIso (((leftTensor T).lift M).cell.app X) :=
      T.forget.map_isIso (leftOperator X M)
    exact NatIso.isIso_of_isIso_app _

theorem left_comparison (X Y : C) :
    ((leftTensor T).family Y).comparison X = δ T.toFunctor Y X := by
  change T.map (Y ◁ T.η.app X) ≫ δ T.toFunctor Y (T.obj X) ≫ T.obj Y ◁ T.μ.app X = _
  rw [← δ_natural_right_assoc,← whiskerLeft_comp,T.right_unit]
  simp

section
variable {K : C → C ⥤ C} (a : ∀ X, tensorRight X ⊣ K X)

theorem left_closed_iff :
    (leftTensor T).ClosedLift a ↔ LeftFusionInvertible T :=
  ((leftTensor T).closed_iff a).trans (left_invertible_iff T)

theorem left_binary_iff :
    Nonempty ((leftTensor T).BinaryAntipode a) ↔ LeftFusionInvertible T :=
  ((leftTensor T).antipode_iff a).trans (left_invertible_iff T)

noncomputable def leftHom (h : LeftFusionInvertible T) (M : T.Algebra) :
    T.Algebra ⥤ T.Algebra :=
  letI := (left_invertible_iff T).mpr h M
  (((leftTensor T).lift M).rightLift (a M.A)).functor

noncomputable def leftClosed (h : LeftFusionInvertible T) (M : T.Algebra) :
    tensorRight M ⊣ leftHom T a h M :=
  ((leftTensor T).liftedAdjunction a ((left_invertible_iff T).mpr h) M).ofNatIsoLeft
    (leftTensorIso T M)

end

def rightLift (M : T.Algebra) : Lifting T T (tensorLeft M.A) where
  cell :=
    { app X := (rightOperator M X).f
      naturality X Y f := by
        change T.map (M.A ◁ f) ≫ δ T.toFunctor M.A Y ≫ M.a ▷ T.obj Y =
          (δ T.toFunctor M.A X ≫ M.a ▷ T.obj X) ≫ M.A ◁ T.map f
        rw [← δ_natural_right_assoc,Category.assoc,whisker_exchange] }
  unit X := rightOperator_unit M X
  mul X := by
    change T.μ.app _ ≫ (rightOperator M X).f =
      T.map (rightOperator M X).f ≫ (δ T.toFunctor _ _ ≫ M.a ▷ T.obj (T.obj X)) ≫
        M.A ◁ T.μ.app X
    rw [Category.assoc,← tensorHom_def]
    exact (rightOperator M X).h.symm

def rightTensor : ParametricLifting T (tensoringLeft C) where
  lift := rightLift T
  natural f X := (rightFamily T X).natural f

def rightTensorIso (M : T.Algebra) :
    ((rightTensor T).lift M).functor ≅ tensorLeft M :=
  NatIso.ofComponents (fun N => Monad.Algebra.isoMk (Iso.refl _) (by
    change T.map (𝟙 _) ≫ (δ T.toFunctor M.A N.A ≫ (M.a ⊗ₘ N.a)) =
      ((δ T.toFunctor _ _ ≫ M.a ▷ T.obj N.A) ≫ M.A ◁ N.a) ≫ 𝟙 _
    simp [tensorHom_def])) (by
      intro X Y f
      apply T.forget.map_injective
      change M.A ◁ f.f ≫ 𝟙 _ = 𝟙 _ ≫ M.A ◁ f.f
      simp)

theorem right_invertible_iff : (rightTensor T).Invertible ↔ RightFusionInvertible T := by
  rw [rightFusion_iff]
  constructor
  · intro h M X
    have := h M
    let _ : IsIso (rightOperator M X).f :=
      inferInstanceAs (IsIso (((rightTensor T).lift M).cell.app X))
    exact T.algebra_iso_of_iso _
  · intro h M
    let _ (X : C) : IsIso (((rightTensor T).lift M).cell.app X) :=
      T.forget.map_isIso (rightOperator M X)
    exact NatIso.isIso_of_isIso_app _

theorem right_comparison (X Y : C) :
    ((rightTensor T).family Y).comparison X = δ T.toFunctor X Y := by
  change T.map (T.η.app X ▷ Y) ≫ δ T.toFunctor (T.obj X) Y ≫ T.μ.app X ▷ T.obj Y = _
  rw [← δ_natural_left_assoc,← comp_whiskerRight,T.right_unit]
  simp

section
variable {K : C → C ⥤ C} (a : ∀ X, tensorLeft X ⊣ K X)

theorem right_closed_iff :
    (rightTensor T).ClosedLift a ↔ RightFusionInvertible T :=
  ((rightTensor T).closed_iff a).trans (right_invertible_iff T)

theorem right_binary_iff :
    Nonempty ((rightTensor T).BinaryAntipode a) ↔ RightFusionInvertible T :=
  ((rightTensor T).antipode_iff a).trans (right_invertible_iff T)

noncomputable def rightHom (h : RightFusionInvertible T) (M : T.Algebra) :
    T.Algebra ⥤ T.Algebra :=
  letI := (right_invertible_iff T).mpr h M
  (((rightTensor T).lift M).rightLift (a M.A)).functor

noncomputable def rightClosed (h : RightFusionInvertible T) (M : T.Algebra) :
    tensorLeft M ⊣ rightHom T a h M :=
  ((rightTensor T).liftedAdjunction a ((right_invertible_iff T).mpr h) M).ofNatIsoLeft
    (rightTensorIso T M)

end

end CatLib.Bimonad
