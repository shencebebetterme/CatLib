/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:34:26 +08:00
-/
module

public import Mathlib.CategoryTheory.Monad.Kleisli
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! # Tensor products of Kleisli arrows -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Kleisli.Adjunction
variable {C : Type*} [Category* C] [MonoidalCategory C]
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

/-- A monad with a lax monoidal structure for which both the unit and
multiplication are monoidal natural transformations. -/
class IsMonoidalMonad (T : Monad C) extends T.toFunctor.LaxMonoidal where
  one : T.η.app (𝟙_ C) = ε
  unit_tensor (X Y : C) : (T.η.app X ⊗ₘ T.η.app Y) ≫ μ X Y = T.η.app (X ⊗ Y)
  mul_one : ε ≫ T.map ε ≫ T.μ.app (𝟙_ C) = ε
  mul_tensor (X Y : C) : μ (T.obj X) (T.obj Y) ≫ T.map (μ X Y) ≫ T.μ.app (X ⊗ Y) =
    (T.μ.app X ⊗ₘ T.μ.app Y) ≫ μ X Y

namespace MonoidalKleisli
open IsMonoidalMonad
variable {T : Monad C} [IsMonoidalMonad T] {A B D E H K : Kleisli T}

theorem unit_monoidal (T : Monad C) [IsMonoidalMonad T] : T.η.IsMonoidal where
  unit := by change 𝟙 _ ≫ _ = _; rw [id_comp,one]
  tensor X Y := by change 𝟙 _ ≫ _ = _; rw [id_comp,unit_tensor]

theorem mul_monoidal (T : Monad C) [IsMonoidalMonad T] : T.μ.IsMonoidal where
  unit := by rw [comp_ε,assoc,mul_one]
  tensor X Y := by rw [comp_μ,assoc,mul_tensor]

def prod (A B : Kleisli T) : Kleisli T := .mk T (A.of ⊗ B.of)

def times (f : A ⟶ B) (g : D ⟶ E) : prod A D ⟶ prod B E :=
  ⟨(f.of ⊗ₘ g.of) ≫ μ T.toFunctor B.of E.of⟩

theorem times_id (A B : Kleisli T) : times (𝟙 A) (𝟙 B) = 𝟙 (prod A B) :=
  Kleisli.hom_ext (unit_tensor A.of B.of)

theorem times_comp (f : A ⟶ B) (g : D ⟶ E) (h : B ⟶ H) (i : E ⟶ K) :
    times f g ≫ times h i = times (f ≫ h) (g ≫ i) := by
  apply Kleisli.hom_ext
  change ((_ ⊗ₘ _) ≫ μ T.toFunctor B.of E.of) ≫
    T.map ((h.of ⊗ₘ i.of) ≫ μ T.toFunctor H.of K.of) ≫ T.μ.app (H.of ⊗ K.of) =
    ((f.of ≫ T.map h.of ≫ T.μ.app _) ⊗ₘ (g.of ≫ T.map i.of ≫ T.μ.app _)) ≫ _
  rw [T.map_comp,assoc,assoc,← μ_natural_assoc,mul_tensor,tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc,assoc,assoc]

theorem pure_times {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) :
    times ((toKleisli T).map f) ((toKleisli T).map g) = (toKleisli T).map (f ⊗ₘ g) := by
  apply Kleisli.hom_ext
  change ((f ≫ T.η.app X) ⊗ₘ (g ≫ T.η.app Z)) ≫ μ T.toFunctor X Z =
    (f ⊗ₘ g) ≫ T.η.app (X ⊗ Z)
  rw [← tensorHom_comp_tensorHom,assoc,unit_tensor]

omit [MonoidalCategory C] [IsMonoidalMonad T] in
theorem pre {X : C} (f : X ⟶ A.of) (g : A ⟶ B) :
    ((toKleisli T).map f ≫ g).of = f ≫ g.of := by
  change (f ≫ T.η.app A.of) ≫ T.map g.of ≫ T.μ.app _ = _
  erw [assoc,← T.η.naturality_assoc,T.left_unit,comp_id]
  rfl

omit [MonoidalCategory C] [IsMonoidalMonad T] in
theorem post {X : C} (f : A ⟶ B) (g : B.of ⟶ X) :
    (f ≫ (toKleisli T).map g).of = f.of ≫ T.map g := by
  change f.of ≫ T.map (g ≫ T.η.app X) ≫ T.μ.app X = _
  erw [T.map_comp,assoc,T.right_unit,comp_id]

theorem times_assoc (f : A ⟶ B) (g : D ⟶ E) (h : H ⟶ K) :
    times (times f g) h ≫ (toKleisli T).map (α_ B.of E.of K.of).hom =
      (toKleisli T).map (α_ A.of D.of H.of).hom ≫ times f (times g h) := by
  apply Kleisli.hom_ext
  rw [post,pre]
  change ((((f.of ⊗ₘ g.of) ≫ μ T.toFunctor B.of E.of) ⊗ₘ h.of) ≫ μ T.toFunctor (B.of ⊗ E.of) K.of) ≫ _ =
    _ ≫ (f.of ⊗ₘ ((g.of ⊗ₘ h.of) ≫ μ T.toFunctor _ _)) ≫ _
  rw [← tensorHom_comp_whiskerRight,← tensorHom_comp_whiskerLeft,assoc,assoc,
    Functor.LaxMonoidal.associativity,associator_naturality_assoc,assoc]
  rfl

theorem times_left (f : A ⟶ B) :
    times (𝟙 (Kleisli.mk T (𝟙_ C))) f ≫ (toKleisli T).map (λ_ B.of).hom =
      (toKleisli T).map (λ_ A.of).hom ≫ f := by
  apply Kleisli.hom_ext
  rw [post,pre]
  change ((T.η.app (𝟙_ C) ⊗ₘ f.of) ≫ μ T.toFunctor _ _) ≫ _ = _
  erw [one,MonoidalCategory.tensorHom_def',assoc,assoc,
    ← Functor.LaxMonoidal.left_unitality,leftUnitor_naturality]

theorem times_right (f : A ⟶ B) :
    times f (𝟙 (Kleisli.mk T (𝟙_ C))) ≫ (toKleisli T).map (ρ_ B.of).hom =
      (toKleisli T).map (ρ_ A.of).hom ≫ f := by
  apply Kleisli.hom_ext
  rw [post,pre]
  change ((f.of ⊗ₘ T.η.app (𝟙_ C)) ≫ μ T.toFunctor _ _) ≫ _ = _
  erw [one,MonoidalCategory.tensorHom_def,assoc,assoc,
    ← Functor.LaxMonoidal.right_unitality,rightUnitor_naturality]

theorem pure_left {X Y : C} (A : Kleisli T) (f : X ⟶ Y) :
    times (𝟙 A) ((toKleisli T).map f) = (toKleisli T).map (A.of ◁ f) := by
  simpa only [CategoryTheory.Functor.map_id,id_tensorHom] using!
    (pure_times (T := T) (𝟙 A.of) f)

theorem pure_right {X Y : C} (f : X ⟶ Y) (A : Kleisli T) :
    times ((toKleisli T).map f) (𝟙 A) = (toKleisli T).map (f ▷ A.of) := by
  simpa only [CategoryTheory.Functor.map_id,tensorHom_id] using!
    (pure_times (T := T) f (𝟙 A.of))

/-- No ambient adjunction or presentation of T is needed. -/
@[instance_reducible] def monoidal (T : Monad C) [IsMonoidalMonad T] :
    MonoidalCategory (Kleisli T) where
  tensorObj := prod
  whiskerLeft A {_ _} f := times (𝟙 A) f
  whiskerRight f B := times f (𝟙 B)
  tensorHom := times
  tensorUnit := Kleisli.mk T (𝟙_ C)
  associator A B D := (toKleisli T).mapIso (α_ A.of B.of D.of)
  leftUnitor A := (toKleisli T).mapIso (λ_ A.of)
  rightUnitor A := (toKleisli T).mapIso (ρ_ A.of)
  tensorHom_def f g := by
    rw [times_comp,comp_id,id_comp]
  id_tensorHom_id := times_id
  tensorHom_comp_tensorHom := times_comp
  whiskerLeft_id := times_id
  id_whiskerRight := times_id
  associator_naturality := times_assoc
  leftUnitor_naturality := times_left
  rightUnitor_naturality := times_right
  pentagon W X Y Z := by
    have e := congrArg (toKleisli T).map (pentagon W.of X.of Y.of Z.of)
    simp only [CategoryTheory.Functor.map_comp,← pure_right,← pure_left] at e
    exact e
  triangle X Y := by
    have e := congrArg (toKleisli T).map (triangle X.of Y.of)
    simp only [CategoryTheory.Functor.map_comp,← pure_right,← pure_left] at e
    exact e

end MonoidalKleisli

end CatLib
