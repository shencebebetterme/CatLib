/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:16:43 +08:00
-/
module

public import CatLib.TensorCategory.Module.RestrictAction

/-! # Restricting a module functor around a monoidal square -/

@[expose] public section
noncomputable section
namespace CatLib.RestrictAction
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
set_option backward.isDefEq.respectTransparency false
open Functor.LaxMonoidal Functor.OplaxMonoidal
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C] [MonoidalCategory D]
    (i : A ⥤ B) [i.Monoidal] (F : B ⥤ D) [F.Monoidal]
    (j : A ⥤ C) [j.Monoidal] (G : C ⥤ D) [G.Monoidal]
    (z : j ⋙ G ≅ i ⋙ F) [z.hom.IsMonoidal]

@[reassoc] theorem square_unit :
    z.hom.app (𝟙_ A) ≫ η (i ⋙ F) = η (j ⋙ G) := by
  apply (cancel_epi (ε (j ⋙ G))).mp
  rw [← Category.assoc,NatTrans.IsMonoidal.unit,Functor.Monoidal.ε_η,Functor.Monoidal.ε_η]

@[reassoc] theorem square_tensor (X Y : A) :
    z.hom.app (X ⊗ Y) ≫ δ (i ⋙ F) X Y =
      δ (j ⋙ G) X Y ≫ (z.hom.app X ⊗ₘ z.hom.app Y) := by
  apply (cancel_epi (μ (j ⋙ G) X Y)).mp
  rw [← Category.assoc,NatTrans.IsMonoidal.tensor,Category.assoc,Functor.Monoidal.μ_δ,
    Category.comp_id,Functor.Monoidal.μ_δ_assoc]

variable {N : Type*} [Category* N] [MonoidalLeftAction D N]

theorem nested_assoc (X Y : A) (n : N) :
    letI := action F N
    letI := action i N
    (αₗ X Y n).hom = δ (i ⋙ F) X Y ⊵ₗ n ≫ (αₗ (F.obj (i.obj X)) (F.obj (i.obj Y)) n).hom := by
  let := action F N
  let := action i N
  change F.map (δ i X Y) ⊵ₗ n ≫ δ F (i.obj X) (i.obj Y) ⊵ₗ n ≫ _ = _
  rw [← comp_actionHomLeft_assoc]
  rfl

theorem nested_unit (n : N) :
    letI := action F N
    letI := action i N
    (λₗ[A] n).hom = η (i ⋙ F) ⊵ₗ n ≫ (λₗ[D] n).hom := by
  let := action F N
  let := action i N
  change F.map (η i) ⊵ₗ n ≫ η F ⊵ₗ n ≫ _ = _
  rw [← comp_actionHomLeft_assoc]
  rfl

theorem tensor_act {X X' Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') (n : N) :
    (f ⊗ₘ g) ⊵ₗ n ≫ (αₗ X' Y' n).hom =
      (αₗ X Y n).hom ≫ X ⊴ₗ g ⊵ₗ n ≫ f ⊵ₗ (Y' ⊙ₗ n) := by
  have e := actionAssocIso_hom_naturality f g (𝟙 n)
  rw [actionHom_id,actionHom_id,actionHom_def'] at e
  exact e

theorem square_assoc (X Y : A) (n : N) :
    z.hom.app (X ⊗ Y) ⊵ₗ n ≫ δ (i ⋙ F) X Y ⊵ₗ n ≫
      (αₗ (F.obj (i.obj X)) (F.obj (i.obj Y)) n).hom =
    (δ (j ⋙ G) X Y ⊵ₗ n ≫ (αₗ (G.obj (j.obj X)) (G.obj (j.obj Y)) n).hom) ≫
      G.obj (j.obj X) ⊴ₗ z.hom.app Y ⊵ₗ n ≫
        z.hom.app X ⊵ₗ (F.obj (i.obj Y) ⊙ₗ n) := by
  rw [← comp_actionHomLeft_assoc,square_tensor,comp_actionHomLeft,Category.assoc]
  erw [tensor_act,Category.assoc]
  rfl

variable {M : Type*} [Category* M] [MonoidalLeftAction A M]

@[instance_reducible] def square (J : M ⥤ N)
    (h : letI := action F N; letI := action i N; J.LeftLinear A) :
    letI := action G N
    letI := action j N
    J.LeftLinear A := by
  let := action F N
  let := action i N
  let := h
  let b (X : A) (m : M) : F.obj (i.obj X) ⊙ₗ J.obj m ≅ J.obj (X ⊙ₗ m) := μₗIso J X m
  have natL {X Y : A} (f : X ⟶ Y) (m : M) :
      F.map (i.map f) ⊵ₗ J.obj m ≫ (b Y m).hom = (b X m).hom ≫ J.map (f ⊵ₗ m) :=
    μₗ_naturality_left J f m
  have natR (X : A) {m n : M} (f : m ⟶ n) :
      F.obj (i.obj X) ⊴ₗ J.map f ≫ (b X n).hom = (b X m).hom ≫ J.map (X ⊴ₗ f) :=
    μₗ_naturality_right J X f
  have unit (m : M) :
      η (i ⋙ F) ⊵ₗ J.obj m ≫ (λₗ[D] (J.obj m)).hom =
        (b (𝟙_ A) m).hom ≫ J.map (λₗ[A] m).hom := by
    rw [← nested_unit]
    exact μₗ_unitality J m
  have mul (X Y : A) (m : M) :
      (b (X ⊗ Y) m).hom ≫ J.map (αₗ X Y m).hom =
        (δ (i ⋙ F) X Y ⊵ₗ J.obj m ≫
          (αₗ (F.obj (i.obj X)) (F.obj (i.obj Y)) (J.obj m)).hom) ≫
        F.obj (i.obj X) ⊴ₗ (b Y m).hom ≫ (b X (Y ⊙ₗ m)).hom := by
    rw [← nested_assoc]
    exact μₗ_associativity J X Y m
  let := action G N
  let := action j N
  let r (X : A) (m : M) := z.hom.app X ⊵ₗ J.obj m ≫ (b X m).hom
  let : J.LaxLeftLinear A := {
    μₗ := r
    μₗ_naturality_left := fun {X Y} f m => by
      change (j ⋙ G).map f ⊵ₗ J.obj m ≫ r Y m = _
      unfold r
      rw [← comp_actionHomLeft_assoc,z.hom.naturality,comp_actionHomLeft,Category.assoc,
        Category.assoc,← natL]
      rfl
    μₗ_naturality_right := fun X {m n} f => by
      change G.obj (j.obj X) ⊴ₗ J.map f ≫ r X n = _
      unfold r
      erw [action_exchange_assoc,Category.assoc,natR]
    μₗ_unitality := fun m => by
      change _ = r _ _ ≫ _
      unfold r
      rw [nested_unit j G,Category.assoc,← unit,← comp_actionHomLeft_assoc,square_unit]
    μₗ_associativity := fun X Y m => by
      change r _ _ ≫ _ = _ ≫ G.obj (j.obj X) ⊴ₗ r Y m ≫ r X _
      unfold r
      rw [nested_assoc j G,Category.assoc,mul,← Category.assoc,
        square_assoc]
      simp only [Category.assoc,actionHomRight_comp]
      erw [action_exchange_assoc (z.hom.app X) (b Y m).hom]
      rfl }
  let (X : A) (m : M) : IsIso (μₗ J X m) := by
    change IsIso (z.hom.app X ⊵ₗ J.obj m ≫ (b X m).hom)
    infer_instance
  exact ModuleInternalHom.leftLinearOfIsIso J

end CatLib.RestrictAction
