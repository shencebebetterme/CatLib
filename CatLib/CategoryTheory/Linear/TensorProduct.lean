/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 17:38:08 +08:00
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-! # Tensor product of linear categories

Objects are pairs and the module of maps between two pairs is the tensor product
of the two Hom modules. Composition multiplies pure tensors componentwise.
This is the linear category of exterior products before taking finite sums.
See López Franco, *Tensor products of finitely cocomplete and abelian categories*, §2.
-/

@[expose] public section
open CategoryTheory
open scoped TensorProduct

namespace CatLib

/-- A pair of objects regarded as an object of the tensor product over `R`. -/
structure LinearTensorProduct (R C D : Type*) where
  left : C
  right : D

namespace LinearTensorProduct

variable {R C D : Type*} [CommRing R] [Category* C] [Category* D]
  [Preadditive C] [Preadditive D] [Linear R C] [Linear R D]

/-- The tensor product of the two modules of morphisms. -/
abbrev Hom (X Y : LinearTensorProduct R C D) :=
  (X.left ⟶ Y.left) ⊗[R] (X.right ⟶ Y.right)

/-- Bilinear composition on tensor products of Hom spaces. -/
def composition (X Y Z : LinearTensorProduct R C D) : Hom X Y →ₗ[R] Hom Y Z →ₗ[R] Hom X Z :=
  TensorProduct.map₂ (Linear.comp X.left Y.left Z.left) (Linear.comp X.right Y.right Z.right)

@[simp] theorem composition_tmul {X Y Z : LinearTensorProduct R C D}
    (f : X.left ⟶ Y.left) (g : X.right ⟶ Y.right)
    (h : Y.left ⟶ Z.left) (i : Y.right ⟶ Z.right) :
    composition X Y Z (f ⊗ₜ[R] g) (h ⊗ₜ[R] i) = (f ≫ h) ⊗ₜ[R] (g ≫ i) := rfl

instance : Category (LinearTensorProduct R C D) where
  Hom := Hom
  id X := 𝟙 X.left ⊗ₜ[R] 𝟙 X.right
  comp {X Y Z} f g := composition X Y Z f g
  id_comp {X Y} f := by
    induction f using TensorProduct.inductionOn with
    | tmul f g => simp
    | add f g hf hg => simp [hf, hg]
  comp_id {X Y} f := by
    induction f using TensorProduct.inductionOn with
    | tmul f g => simp
    | add f g hf hg => simp [hf, hg]
  assoc {W X Y Z} f g h := by
    induction f using TensorProduct.inductionOn with
    | add f f' hf hf' => simp [hf, hf']
    | tmul a b =>
      induction g using TensorProduct.inductionOn with
      | add g g' hg hg' => simp [hg, hg']
      | tmul c d =>
        induction h using TensorProduct.inductionOn with
        | tmul e f => simp
        | add h h' hh hh' => simp only [map_add, hh, hh']

instance : Preadditive (LinearTensorProduct R C D) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Hom X Y))
  add_comp X Y Z f g h := LinearMap.congr_fun ((composition X Y Z).map_add f g) h
  comp_add X Y Z f g h := (composition X Y Z f).map_add g h

instance : Linear R (LinearTensorProduct R C D) where
  homModule X Y := inferInstanceAs (Module R (Hom X Y))
  smul_comp X Y Z r f g := LinearMap.congr_fun ((composition X Y Z).map_smul r f) g
  comp_smul X Y Z f r g := (composition X Y Z f).map_smul r g

variable (R C D)

/-- The exterior bifunctor sends a pair of maps to their pure tensor. -/
def exterior : C × D ⥤ LinearTensorProduct R C D where
  obj X := ⟨X.1, X.2⟩
  map f := f.1 ⊗ₜ[R] f.2

instance (Y : D) : (Prod.sectL C Y ⋙ exterior R C D).Additive where
  map_add := TensorProduct.add_tmul _ _ _

instance (X : C) : (Prod.sectR X D ⋙ exterior R C D).Additive where
  map_add := TensorProduct.tmul_add _ _ _

instance (Y : D) : (Prod.sectL C Y ⋙ exterior R C D).Linear R where
  map_smul f r := by
    change (r • f) ⊗ₜ[R] 𝟙 Y = r • (f ⊗ₜ[R] 𝟙 Y)
    exact TensorProduct.smul_tmul' r f _

instance (X : C) : (Prod.sectR X D ⋙ exterior R C D).Linear R where
  map_smul g r := by
    change 𝟙 X ⊗ₜ[R] (r • g) = r • (𝟙 X ⊗ₜ[R] g)
    exact TensorProduct.tmul_smul r _ g

variable {C D} {A : Type*} [Category* A] [Preadditive A] [Linear R A]
open scoped Prod

section Lift

variable (F : C × D ⥤ A)
  [∀ Y, (Prod.sectL C Y ⋙ F).Additive] [∀ Y, (Prod.sectL C Y ⋙ F).Linear R]
  [∀ X, (Prod.sectR X D ⋙ F).Additive] [∀ X, (Prod.sectR X D ⋙ F).Linear R]

/-- Extend the action of a separately linear bifunctor from pure tensors to Hom modules. -/
def liftHom (X Y : LinearTensorProduct R C D) :
    Hom X Y →ₗ[R] F.obj (X.left, X.right) ⟶ F.obj (Y.left, Y.right) :=
  TensorProduct.lift ((Linear.comp _ (F.obj (Y.left, X.right)) _).compl₁₂
    ((Prod.sectL C X.right ⋙ F).mapLinearMap R) ((Prod.sectR Y.left D ⋙ F).mapLinearMap R))

@[simp] theorem liftHom_tmul {X Y : LinearTensorProduct R C D}
    (f : X.left ⟶ Y.left) (g : X.right ⟶ Y.right) :
    liftHom R F X Y (f ⊗ₜ[R] g) = F.map (f ×ₘ g) := by
  change F.map (f ×ₘ 𝟙 _) ≫ F.map (𝟙 _ ×ₘ g) = _
  rw [← F.map_comp]
  simp

/-- The linear functor extending a separately additive, separately linear bifunctor. -/
def lift : LinearTensorProduct R C D ⥤ A where
  obj X := F.obj (X.left, X.right)
  map {X Y} := liftHom R F X Y
  map_id X := (liftHom_tmul R F _ _).trans (F.map_id _)
  map_comp {X Y Z} f g := by
    change liftHom R F X Z (composition X Y Z f g) = liftHom R F X Y f ≫ liftHom R F Y Z g
    induction f using TensorProduct.inductionOn with
    | add f f' hf hf' => simp [hf, hf']
    | tmul a b =>
      induction g using TensorProduct.inductionOn with
      | add g g' hg hg' => simp only [map_add, Preadditive.comp_add, hg, hg']
      | tmul c d =>
        rw [composition_tmul, liftHom_tmul, liftHom_tmul, liftHom_tmul, ← F.map_comp]
        rfl

instance : (lift R F).Additive where
  map_add {X Y} {f g} := (liftHom R F X Y).map_add f g

instance : (lift R F).Linear R where
  map_smul {X Y} f r := (liftHom R F X Y).map_smul r f

/-- On exterior products the lift recovers the original bifunctor. -/
def exteriorLiftIso : exterior R C D ⋙ lift R F ≅ F :=
  NatIso.ofComponents (fun X => Iso.refl (F.obj X)) (fun {X Y} f => by
    change liftHom R F ⟨X.1, X.2⟩ ⟨Y.1, Y.2⟩ _ ≫ 𝟙 (F.obj Y) = 𝟙 (F.obj X) ≫ F.map f
    rw [Category.comp_id, Category.id_comp]
    exact liftHom_tmul R F _ _)

end Lift

section Map

variable {C' D' : Type*} [Category* C'] [Category* D'] [Preadditive C'] [Preadditive D']
  [Linear R C'] [Linear R D'] (F : C ⥤ C') (G : D ⥤ D') [F.Additive] [G.Additive]
  [F.Linear R] [G.Linear R]

/-- Apply linear functors in both variables of the linear tensor product. -/
def map : LinearTensorProduct R C D ⥤ LinearTensorProduct R C' D' where
  obj X := ⟨F.obj X.left, G.obj X.right⟩
  map f := TensorProduct.map (F.mapLinearMap R) (G.mapLinearMap R) f
  map_id X := by
    change F.map (𝟙 X.left) ⊗ₜ[R] G.map (𝟙 X.right) = _
    rw [F.map_id, G.map_id]
    rfl
  map_comp {X Y Z} f g := by
    change TensorProduct.map _ _ (composition X Y Z f g) =
      composition ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ (TensorProduct.map _ _ f) (TensorProduct.map _ _ g)
    induction f using TensorProduct.inductionOn with
    | add f f' hf hf' => simp [hf, hf']
    | tmul a b =>
      induction g using TensorProduct.inductionOn with
      | add g g' hg hg' => simp only [map_add, hg, hg']
      | tmul c d => simp; rfl

instance : (map R F G).Additive where
  map_add := (TensorProduct.map (F.mapLinearMap R) (G.mapLinearMap R)).map_add _ _

instance : (map R F G).Linear R where
  map_smul _ _ := (TensorProduct.map (F.mapLinearMap R) (G.mapLinearMap R)).map_smul _ _

/-- Tensoring two fully faithful linear functors preserves full faithfulness. -/
noncomputable def fullyFaithfulMap (hF : F.FullyFaithful) (hG : G.FullyFaithful) :
    (map R F G).FullyFaithful := by
  let hom (X Y : LinearTensorProduct R C D) := TensorProduct.congr
    (LinearEquiv.ofBijective (F.mapLinearMap R (X := X.left) (Y := Y.left)) hF.homEquiv.bijective)
    (LinearEquiv.ofBijective (G.mapLinearMap R (X := X.right) (Y := Y.right)) hG.homEquiv.bijective)
  exact { preimage := fun {X Y} => (hom X Y).symm
          map_preimage := fun {X Y} f => (hom X Y).apply_symm_apply f
          preimage_map := fun {X Y} f => (hom X Y).symm_apply_apply f }

end Map

variable {F G : LinearTensorProduct R C D ⥤ A} [F.Additive] [G.Additive]

omit [Linear R A] in
/-- Naturality on pure tensors suffices to extend a transformation uniquely.
Only additivity of the functors is needed for this part. -/
theorem existsUnique_natTrans (α : exterior R C D ⋙ F ⟶ exterior R C D ⋙ G) :
    ∃! β : F ⟶ G, Functor.whiskerLeft (exterior R C D) β = α := by
  let app (X : LinearTensorProduct R C D) : F.obj X ⟶ G.obj X := α.app (X.left, X.right)
  let β : F ⟶ G :=
    { app := app
      naturality := fun {X Y} f => by
        induction f using TensorProduct.inductionOn with
        | tmul a b => exact α.naturality (a ×ₘ b)
        | add f g hf hg =>
          rw [F.map_add, G.map_add, Preadditive.add_comp, Preadditive.comp_add, hf, hg] }
  refine ⟨β, rfl, fun γ h => ?_⟩
  ext X
  exact congrArg (fun t => NatTrans.app t (X.left, X.right)) h

end LinearTensorProduct
end CatLib
