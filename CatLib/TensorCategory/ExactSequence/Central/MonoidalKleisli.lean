/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:38:19 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.KleisliUniversal
public import CatLib.TensorCategory.ExactSequence.Central.Kleisli

/-! # Uniqueness and projection formulas for the monoidal Kleisli comparison -/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalKleisli
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Kleisli.Adjunction
variable {C : Type*} [Category* C] [MonoidalCategory C]
set_option maxHeartbeats 500000
open Functor.Monoidal Functor.OplaxMonoidal TensorFunctor
variable {D : Type*} [Category* D] [MonoidalCategory D]
  {F : C ⥤ D} {R : D ⥤ C} (a : F ⊣ R) [F.Monoidal] [R.LaxMonoidal] [a.IsMonoidal]
attribute [local instance] ofAdjunction monoidal free forget strongComparison
local notation "T" => a.toMonad
local notation "L" => toKleisli (T)
local notation "K" => KleisliComparison.comparison a
local notation "b" => adj (T)
set_option backward.isDefEq.respectTransparency false

variable {H : Kleisli a.toMonad ⥤ D} (e : toKleisli a.toMonad ⋙ H ≅ F)
  (h : ∀ Y : Kleisli a.toMonad, H.map ((adj a.toMonad).counit.app Y) ≫ e.hom.app Y.of =
    e.hom.app (a.toMonad.obj Y.of) ≫ a.counit.app (F.obj Y.of))

omit [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal] [R.LaxMonoidal] [a.IsMonoidal] in
theorem factor {X Y : Kleisli (T)} (f : X ⟶ Y) :
    f = (L).map f.of ≫ (b).counit.app Y := by
  apply Kleisli.hom_ext
  erw [pre]
  exact (comp_id f.of).symm

/-- The action on the free objects and compatibility with the counit
determine the comparison on every arrow. -/
def uniqueIso : H ≅ (K) :=
  NatIso.ofComponents (fun X => e.app X.of) fun {X Y} f => by
    change H.map f ≫ e.hom.app Y.of = e.hom.app X.of ≫ F.map f.of ≫ a.counit.app (F.obj Y.of)
    have u := congrArg H.map (factor a f)
    rw [H.map_comp] at u
    rw [u,assoc,h,← e.hom.naturality_assoc f.of]
    rfl

include h in
omit [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal] [R.LaxMonoidal] [a.IsMonoidal] in
theorem uniqueIso_eq (i : H ≅ (K)) (w : ∀ X, i.hom.app ((L).obj X) = e.hom.app X) :
    i = uniqueIso a e h := by
  apply Iso.ext
  exact NatTrans.ext (funext fun X => w X.of)

include h in
theorem unique_monoidal [H.LaxMonoidal] [he : e.hom.IsMonoidal] :
    (uniqueIso a e h).hom.IsMonoidal where
  unit := by
    have u := he.unit
    change (ε H ≫ H.map (𝟙 _)) ≫ e.hom.app _ = _ at u
    rw [H.map_id,comp_id] at u
    exact u
  tensor X Y := by
    have u := he.tensor X.of Y.of
    change (μ H _ _ ≫ H.map (𝟙 _)) ≫ e.hom.app _ = _ at u
    rw [H.map_id,comp_id] at u
    exact u

open KleisliComparison in
theorem left_projection (X : C) (V : Kleisli (T)) :
    projLeft (b) X V = projLeft a X ((K).obj V) ≫ R.map (μ F X V.of) := by
  rw [projLeft,transpose,projLeft,← a.homEquiv_naturality_right]
  apply congrArg (a.homEquiv _ _)
  have d : δ (L) X ((fromKleisli (T)).obj V) = 𝟙 _ := rfl
  rw [d,id_comp,map_whiskerLeft,counit,assoc]
  rfl

open KleisliComparison in
theorem right_projection (V : Kleisli (T)) (X : C) :
    projRight (b) V X = projRight a ((K).obj V) X ≫ R.map (μ F V.of X) := by
  rw [projRight,transpose,projRight,← a.homEquiv_naturality_right]
  apply congrArg (a.homEquiv _ _)
  have d : δ (L) ((fromKleisli (T)).obj V) X = 𝟙 _ := rfl
  rw [d,id_comp,map_whiskerRight,counit,assoc]
  rfl

theorem projection [ProjectionFormula a] : ProjectionFormula (b) where
  left X V := by rw [left_projection]; infer_instance
  right V X := by rw [right_projection]; infer_instance

end CatLib.MonoidalKleisli
