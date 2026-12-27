/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 17:47:41 +08:00
-/
import CatLib.CategoryTheory.Semisimple.DeligneEquivalence

open CategoryTheory CategoryTheory.Limits CatLib
open scoped TensorProduct
universe v u

variable (k : Type*) [Field k] {C D P : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} P]
  [Abelian C] [Abelian D] [Abelian P] [Linear k C] [Linear k D] [Linear k P]

example {X Y : C} {U V : D} (f : X ⟶ Y) (g : U ⟶ V) :
    (LinearTensorProduct.exterior k C D).map (Prod.mkHom f g) = f ⊗ₜ[k] g := rfl

attribute [local instance] Abelian.hasFiniteBiproducts
variable [∀ X : C, Projective X] [∀ Y : D, Projective Y] [∀ Z : P, Projective Z]
  (J : LinearTensorProduct k C D ⥤ P) [J.Additive] [J.Linear k] (ff : J.FullyFaithful)
  (gen : ∀ Z : P, ∃ (n : ℕ) (s : Fin n → LinearTensorProduct k C D),
    Nonempty ((⨁ fun i => J.obj (s i)) ≅ Z))
  {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]

-- A client supplies Hom spaces and generators, then extends its own bifunctor.
example (H : RightExactBilinearFunctor k C D A) :
    ∃ F : RightExactLinearFunctor k P A,
      Nonempty (LinearTensorProduct.exterior k C D ⋙ J ⋙ F.obj ≅ H.obj) := by
  let T := DeligneTensorProduct.ofSemisimpleGenerators k J ff gen
  exact ⟨T.lift H, ⟨Functor.isoWhiskerRight (DeligneTensorProduct.exteriorOfGeneratorsIso k J).symm _ ≪≫
    T.liftIso H⟩⟩

#print axioms CatLib.DeligneTensorProduct.ofSemisimpleGenerators

section Fusion
variable (K : Type u) [Field K] [IsAlgClosed K] (E F : Type (u+1))
  [Category.{u} E] [Category.{u} F] [FusionCategory K E] [FusionCategory K F]
  {B : Type (u+1)} [Category.{u} B] [Abelian B] [Linear K B]

-- Construct the representing category and extend a client bifunctor using only fusion instances.
example (H : RightExactBilinearFunctor K E F B) :
    ∃ L : RightExactLinearFunctor K _ B,
      Nonempty ((DeligneTensorProduct.ofMultifusion K E F).tensor.obj ⋙ L.obj ≅ H.obj) := by
  let T := DeligneTensorProduct.ofMultifusion K E F
  exact ⟨T.lift H, ⟨T.liftIso H⟩⟩

-- The same exterior product is recognized by its Hom spaces and finite sums.
example (H : RightExactBilinearFunctor K E F B) :
    TensorCategory.IsDeligneProduct K H.obj ↔
      ((DeligneTensorProduct.ofMultifusion K E F).lift H).obj.IsEquivalence :=
  (DeligneTensorProduct.ofMultifusion K E F).isDeligneProduct_iff_isEquivalence_lift_of_multifusion H

#print axioms CatLib.DeligneTensorProduct.isDeligneProduct_iff_isEquivalence_lift
#print axioms CatLib.DeligneTensorProduct.ofMultifusion
#print axioms CatLib.DeligneTensorProduct.simpleEquivRepIso
end Fusion
