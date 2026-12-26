/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Averaging a transformation of balanced functors over a monoidal category with an averaging
datum.
-/
public import CatLib.FusionCategory.Ostrik.Lineator
public import CatLib.TensorCategory.Module.Dual.CenterCoend
public import CatLib.CategoryTheory.Abelian.AdjointFunctor
public import Mathlib.Algebra.DualNumber
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Monad.Algebra
public import Mathlib.CategoryTheory.Monad.Coequalizer
public import Mathlib.CategoryTheory.Monad.Limits
public import Mathlib.CategoryTheory.Preadditive.EilenbergMoore
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Logic.Small.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section
/-! # Averaging transformations of balanced functors -/

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory Pivotal

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u v₁ u₁ v₂ u₂

section Insert

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞]

/-- Insert a coevaluation of `U` on the left of `Z'`. -/
def coendInsert (U U' Z' : 𝒞) [ExactPairing U U'] : Z' ⟶ U ⊗ (U' ⊗ Z') :=
  (λ_ Z').inv ≫ η_ U U' ▷ Z' ≫ (α_ U U' Z').hom

/-- The morphism `coendPushRight` is the insertion `coendInsert` of a coevaluation of `U` on the
left of `Z'`, tensored with `Z ⊗ U`, up to associativity isomorphisms. -/
theorem coendPushRight_eq_coendInsert (U U' Z' Z : 𝒞) [ExactPairing U U'] :
    coendPushRight U U' Z' Z =
      (α_ Z' Z U).hom ≫ coendInsert U U' Z' ▷ (Z ⊗ U) ≫ (α_ U (U' ⊗ Z') (Z ⊗ U)).hom := by
  dsimp only [coendPushRight, coendInsert]
  monoidal

/-- Inserting a coevaluation of `U` on the left of `Z'` and then evaluating `Z ⊗ U` against `U' ⊗
Z'` is evaluating `Z` against `Z'`, by the zigzag identity of `U`. -/
theorem coendInsert_evaluation (U U' Z Z' : 𝒞) [ExactPairing U U'] [ExactPairing Z Z'] :
    coendInsert U U' Z' ▷ (Z ⊗ U) ≫ (α_ U (U' ⊗ Z') (Z ⊗ U)).hom ≫
        U ◁ ε_ (Z ⊗ U) (U' ⊗ Z') ≫ (ρ_ U).hom =
      (α_ Z' Z U).inv ≫ ε_ Z Z' ▷ U ≫ (λ_ U).hom := by
  dsimp only [coendInsert]
  rw [ExactPairing.tensor_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ (η_ U U' ▷ ((Z' ⊗ Z) ⊗ U) ≫ (U ⊗ U') ◁ (ε_ Z Z' ▷ U)) ⊗≫ U ◁ ε_ U U' ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ 𝒞 ◁ (ε_ Z Z' ▷ U) ≫ η_ U U' ▷ (𝟙_ 𝒞 ⊗ U)) ⊗≫ U ◁ ε_ U U' ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ε_ Z Z' ▷ U ⊗≫ (η_ U U' ▷ U ⊗≫ U ◁ ε_ U U') ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

variable {N : Type u₁} [Category.{v₁} N] [MonoidalLeftAction 𝒞 N]

/-- The pentagon law of a left action, solved for the action of an associativity isomorphism. -/
@[reassoc]
theorem associator_actionHomLeft_comp (c₁ c₂ c₃ : 𝒞) (d : N) :
    (α_ c₁ c₂ c₃).hom ⊵ₗ d ≫ (αₗ c₁ (c₂ ⊗ c₃) d).hom =
      (αₗ (c₁ ⊗ c₂) c₃ d).hom ≫ (αₗ c₁ c₂ (c₃ ⊙ₗ d)).hom ≫ c₁ ⊴ₗ (αₗ c₂ c₃ d).inv := by
  rw [← MonoidalLeftAction.associator_actionHom_assoc,
    ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id,
    MonoidalLeftAction.actionHomRight_id, Category.comp_id]

/-- The action of `coendPushRight` on an object `n` is the action of `coendInsert` on `(Z ⊗ U) ⊙ₗ
n`, up to the associativity isomorphisms of the action. -/
theorem coendPushRight_actionHomLeft (U U' Z' Z : 𝒞) [ExactPairing U U'] (n : N) :
    coendPushRight U U' Z' Z ⊵ₗ n ≫ (αₗ U ((U' ⊗ Z') ⊗ (Z ⊗ U)) n).hom ≫
        U ⊴ₗ (αₗ (U' ⊗ Z') (Z ⊗ U) n).hom ≫ (αₗ U (U' ⊗ Z') ((Z ⊗ U) ⊙ₗ n)).inv =
      (α_ Z' Z U).hom ⊵ₗ n ≫ (αₗ Z' (Z ⊗ U) n).hom ≫
        coendInsert U U' Z' ⊵ₗ ((Z ⊗ U) ⊙ₗ n) := by
  rw [coendPushRight_eq_coendInsert, MonoidalLeftAction.comp_actionHomLeft,
    MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.whiskerRight_actionHomLeft]
  simp only [Category.assoc]
  rw [MonoidalLeftAction.associator_actionHom_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- The acted form of `coendInsert_evaluation`: on an object of a left module category, inserting
a coevaluation of `U` and then evaluating `Z ⊗ U` against `U' ⊗ Z'` is evaluating `Z` against
`Z'`. -/
theorem coendInsert_actionHomLeft_evaluation (U U' Z Z' : 𝒞) [ExactPairing U U']
    [ExactPairing Z Z'] (n : N) :
    coendInsert U U' Z' ⊵ₗ ((Z ⊗ U) ⊙ₗ n) ≫ (αₗ U (U' ⊗ Z') ((Z ⊗ U) ⊙ₗ n)).hom ≫
        U ⊴ₗ ((αₗ (U' ⊗ Z') (Z ⊗ U) n).inv ≫ ε_ (Z ⊗ U) (U' ⊗ Z') ⊵ₗ n ≫ (λₗ n).hom) =
      Z' ⊴ₗ (αₗ Z U n).hom ≫ (αₗ Z' Z (U ⊙ₗ n)).inv ≫ ε_ Z Z' ⊵ₗ (U ⊙ₗ n) ≫
        (λₗ (U ⊙ₗ n)).hom := by
  have hL : (αₗ Z' (Z ⊗ U) n).hom ≫ coendInsert U U' Z' ⊵ₗ ((Z ⊗ U) ⊙ₗ n) ≫
      (αₗ U (U' ⊗ Z') ((Z ⊗ U) ⊙ₗ n)).hom ≫
        U ⊴ₗ ((αₗ (U' ⊗ Z') (Z ⊗ U) n).inv ≫ ε_ (Z ⊗ U) (U' ⊗ Z') ⊵ₗ n ≫ (λₗ n).hom) =
      (coendInsert U U' Z' ▷ (Z ⊗ U) ≫ (α_ U (U' ⊗ Z') (Z ⊗ U)).hom ≫
        U ◁ ε_ (Z ⊗ U) (U' ⊗ Z') ≫ (ρ_ U).hom) ⊵ₗ n := by
    rw [MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.comp_actionHomLeft,
      MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.whiskerRight_actionHomLeft,
      MonoidalLeftAction.whiskerLeft_actionHomLeft, MonoidalLeftAction.rightUnitor_actionHom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalLeftAction.actionHomRight_comp]
    rw [associator_actionHomLeft_comp_assoc, Iso.inv_hom_id_assoc]
  have hR : (αₗ Z' (Z ⊗ U) n).hom ≫ Z' ⊴ₗ (αₗ Z U n).hom ≫ (αₗ Z' Z (U ⊙ₗ n)).inv ≫
      ε_ Z Z' ⊵ₗ (U ⊙ₗ n) ≫ (λₗ (U ⊙ₗ n)).hom =
      ((α_ Z' Z U).inv ≫ ε_ Z Z' ▷ U ≫ (λ_ U).hom) ⊵ₗ n := by
    rw [MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.comp_actionHomLeft,
      MonoidalLeftAction.whiskerRight_actionHomLeft, MonoidalLeftAction.leftUnitor_actionHom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← cancel_epi ((α_ Z' Z U).hom ⊵ₗ n), associator_actionHomLeft_comp_assoc,
      ← MonoidalLeftAction.comp_actionHomLeft_assoc, Iso.hom_inv_id,
      MonoidalLeftAction.id_actionHomLeft, Category.id_comp,
      ← MonoidalLeftAction.actionHomRight_comp_assoc, Iso.inv_hom_id,
      MonoidalLeftAction.actionHomRight_id, Category.id_comp, Iso.hom_inv_id_assoc]
  rw [← cancel_epi (αₗ Z' (Z ⊗ U) n).hom, hL, hR, coendInsert_evaluation]

end Insert

section Family

variable (𝒞 : Type u) [Category.{v} 𝒞] [MonoidalCategory 𝒞]
variable {N : Type u₁} [Category.{v₁} N] [MonoidalLeftAction 𝒞 N]
variable {L : Type u₂} [Category.{v₂} L]

/-- A family of morphisms `Φ (c ⊙ₗ n) ⟶ Γ (c ⊙ₗ n)`, natural in the acting object `c` and in
the object `n`. -/
@[ext]
structure ActionFamily (Φ Γ : N ⥤ L) where
  /-- The morphisms of the family. -/
  app (c : 𝒞) (n : N) : Φ.obj (c ⊙ₗ n) ⟶ Γ.obj (c ⊙ₗ n)
  /-- Naturality in the acting object. -/
  naturality_left {c c' : 𝒞} (g : c ⟶ c') (n : N) :
    Φ.map (g ⊵ₗ n) ≫ app c' n = app c n ≫ Γ.map (g ⊵ₗ n)
  /-- Naturality in the object acted on. -/
  naturality_right (c : 𝒞) {n n' : N} (h : n ⟶ n') :
    Φ.map (c ⊴ₗ h) ≫ app c n' = app c n ≫ Γ.map (c ⊴ₗ h)

end Family

namespace ActionFamily

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞]
variable {N : Type u₁} [Category.{v₁} N] [MonoidalLeftAction 𝒞 N]
variable {L : Type u₂} [Category.{v₂} L]
variable {Φ Γ : N ⥤ L}

attribute [reassoc] naturality_left naturality_right

/-- The family of a natural transformation: its components at the objects `c ⊙ₗ n`. -/
@[simps]
def ofNatTrans (φ : Φ ⟶ Γ) : ActionFamily 𝒞 Φ Γ where
  app c n := φ.app (c ⊙ₗ n)
  naturality_left _ _ := φ.naturality _
  naturality_right _ _ _ _ := φ.naturality _

/-- A family followed by a natural transformation of the target. -/
@[simps]
def postcomp (t : ActionFamily 𝒞 Φ Γ) {Γ' : N ⥤ L} (b : Γ ⟶ Γ') : ActionFamily 𝒞 Φ Γ' where
  app c n := t.app c n ≫ b.app (c ⊙ₗ n)
  naturality_left g n := by
    rw [t.naturality_left_assoc, Category.assoc, b.naturality]
  naturality_right c _ _ h := by
    rw [t.naturality_right_assoc, Category.assoc, b.naturality]

/-- The family shifted by an object `U`: between the functors `Φ (U ⊙ₗ -)` and `Γ (U ⊙ₗ -)`,
the component at `d` is the component at `U ⊗ d`. -/
@[simps]
def shift (t : ActionFamily 𝒞 Φ Γ) (U : 𝒞) :
    ActionFamily 𝒞 (MonoidalLeftAction.actionLeft N U ⋙ Φ)
      (MonoidalLeftAction.actionLeft N U ⋙ Γ) where
  app d n := Φ.map (αₗ U d n).inv ≫ t.app (U ⊗ d) n ≫ Γ.map (αₗ U d n).hom
  naturality_left {d d'} g n := by
    have h1 : U ⊴ₗ (g ⊵ₗ n) ≫ (αₗ U d' n).inv = (αₗ U d n).inv ≫ (U ◁ g) ⊵ₗ n := by
      rw [MonoidalLeftAction.whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc]
    have h2 : (U ◁ g) ⊵ₗ n ≫ (αₗ U d' n).hom = (αₗ U d n).hom ≫ U ⊴ₗ (g ⊵ₗ n) := by
      rw [MonoidalLeftAction.whiskerLeft_actionHomLeft, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    change Φ.map (U ⊴ₗ (g ⊵ₗ n)) ≫ Φ.map (αₗ U d' n).inv ≫ t.app (U ⊗ d') n ≫
        Γ.map (αₗ U d' n).hom =
      (Φ.map (αₗ U d n).inv ≫ t.app (U ⊗ d) n ≫ Γ.map (αₗ U d n).hom) ≫
        Γ.map (U ⊴ₗ (g ⊵ₗ n))
    rw [← Category.assoc, ← Φ.map_comp, h1, Φ.map_comp, Category.assoc,
      t.naturality_left_assoc, ← Γ.map_comp, h2, Γ.map_comp, Category.assoc, Category.assoc]
  naturality_right d {n n'} h := by
    have h1 : U ⊴ₗ (d ⊴ₗ h) ≫ (αₗ U d n').inv = (αₗ U d n).inv ≫ (U ⊗ d) ⊴ₗ h := by
      rw [MonoidalLeftAction.tensor_actionHomRight, Iso.inv_hom_id_assoc]
    have h2 : (U ⊗ d) ⊴ₗ h ≫ (αₗ U d n').hom = (αₗ U d n).hom ≫ U ⊴ₗ (d ⊴ₗ h) := by
      rw [MonoidalLeftAction.tensor_actionHomRight, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    change Φ.map (U ⊴ₗ (d ⊴ₗ h)) ≫ Φ.map (αₗ U d n').inv ≫ t.app (U ⊗ d) n' ≫
        Γ.map (αₗ U d n').hom =
      (Φ.map (αₗ U d n).inv ≫ t.app (U ⊗ d) n ≫ Γ.map (αₗ U d n).hom) ≫
        Γ.map (U ⊴ₗ (d ⊴ₗ h))
    rw [← Category.assoc, ← Φ.map_comp, h1, Φ.map_comp, Category.assoc,
      t.naturality_right_assoc, ← Γ.map_comp, h2, Γ.map_comp, Category.assoc, Category.assoc]

section Average

variable (t : ActionFamily 𝒞 Φ Γ)

/-- The morphism `Φ ((Z' ⊗ Z) ⊙ₗ n) ⟶ Γ n` attached to an object `Z` with a right dual `Z'`:
apply the component of the family at `Z'` to `Z ⊙ₗ n`, and evaluate. -/
def conj (Z Z' : 𝒞) [ExactPairing Z Z'] (n : N) : Φ.obj ((Z' ⊗ Z) ⊙ₗ n) ⟶ Γ.obj n :=
  Φ.map (αₗ Z' Z n).hom ≫ t.app Z' (Z ⊙ₗ n) ≫
    Γ.map ((αₗ Z' Z n).inv ≫ ε_ Z Z' ⊵ₗ n ≫ (λₗ n).hom)

/-- The morphisms `conj` are dinatural in `Z`. -/
theorem conj_dinatural (Z Z' W W' : 𝒞) [ExactPairing Z Z'] [ExactPairing W W'] (f : Z ⟶ W)
    (n : N) :
    Φ.map ((rightMate Z Z' W W' f ▷ Z) ⊵ₗ n) ≫ t.conj Z Z' n =
      Φ.map ((W' ◁ f) ⊵ₗ n) ≫ t.conj W W' n := by
  have hL : (rightMate Z Z' W W' f ▷ Z) ⊵ₗ n ≫ (αₗ Z' Z n).hom =
      (αₗ W' Z n).hom ≫ rightMate Z Z' W W' f ⊵ₗ (Z ⊙ₗ n) := by
    rw [MonoidalLeftAction.whiskerRight_actionHomLeft, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hL' : rightMate Z Z' W W' f ⊵ₗ (Z ⊙ₗ n) ≫ (αₗ Z' Z n).inv =
      (αₗ W' Z n).inv ≫ (rightMate Z Z' W W' f ▷ Z) ⊵ₗ n := by
    rw [MonoidalLeftAction.whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc]
  have hR : (W' ◁ f) ⊵ₗ n ≫ (αₗ W' W n).hom = (αₗ W' Z n).hom ≫ W' ⊴ₗ (f ⊵ₗ n) := by
    rw [MonoidalLeftAction.whiskerLeft_actionHomLeft, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hR' : W' ⊴ₗ (f ⊵ₗ n) ≫ (αₗ W' W n).inv = (αₗ W' Z n).inv ≫ (W' ◁ f) ⊵ₗ n := by
    rw [MonoidalLeftAction.whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc]
  have hε : (rightMate Z Z' W W' f ▷ Z) ⊵ₗ n ≫ ε_ Z Z' ⊵ₗ n =
      (W' ◁ f) ⊵ₗ n ≫ ε_ W W' ⊵ₗ n := by
    rw [← MonoidalLeftAction.comp_actionHomLeft, ← MonoidalLeftAction.comp_actionHomLeft,
      rightMate_evaluation]
  calc Φ.map ((rightMate Z Z' W W' f ▷ Z) ⊵ₗ n) ≫ t.conj Z Z' n
      = Φ.map (αₗ W' Z n).hom ≫ t.app W' (Z ⊙ₗ n) ≫
          Γ.map ((αₗ W' Z n).inv ≫ (rightMate Z Z' W W' f ▷ Z) ⊵ₗ n ≫ ε_ Z Z' ⊵ₗ n ≫
            (λₗ n).hom) := by
        rw [conj, ← Category.assoc, ← Φ.map_comp, hL, Φ.map_comp, Category.assoc,
          t.naturality_left_assoc, ← Γ.map_comp, ← Category.assoc (_ ⊵ₗ _), hL',
          Category.assoc]
    _ = Φ.map (αₗ W' Z n).hom ≫ t.app W' (Z ⊙ₗ n) ≫
          Γ.map ((αₗ W' Z n).inv ≫ (W' ◁ f) ⊵ₗ n ≫ ε_ W W' ⊵ₗ n ≫ (λₗ n).hom) := by
        rw [← Category.assoc (_ ⊵ₗ n) (ε_ Z Z' ⊵ₗ n), hε, Category.assoc]
    _ = _ := by
        symm
        rw [conj, ← Category.assoc, ← Φ.map_comp, hR, Φ.map_comp, Category.assoc,
          t.naturality_right_assoc, ← Γ.map_comp, ← Category.assoc (_ ⊴ₗ _), hR',
          Category.assoc]

/-- The morphisms `conj` are natural in `n`. -/
theorem conj_naturality (Z Z' : 𝒞) [ExactPairing Z Z'] {n n' : N} (h : n ⟶ n') :
    Φ.map ((Z' ⊗ Z) ⊴ₗ h) ≫ t.conj Z Z' n' = t.conj Z Z' n ≫ Γ.map h := by
  have h1 : (Z' ⊗ Z) ⊴ₗ h ≫ (αₗ Z' Z n').hom = (αₗ Z' Z n).hom ≫ Z' ⊴ₗ (Z ⊴ₗ h) := by
    rw [MonoidalLeftAction.tensor_actionHomRight, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have h2 : Z' ⊴ₗ (Z ⊴ₗ h) ≫ (αₗ Z' Z n').inv ≫ ε_ Z Z' ⊵ₗ n' ≫ (λₗ n').hom =
      ((αₗ Z' Z n).inv ≫ ε_ Z Z' ⊵ₗ n ≫ (λₗ n).hom) ≫ h := by
    have h3 : Z' ⊴ₗ (Z ⊴ₗ h) ≫ (αₗ Z' Z n').inv = (αₗ Z' Z n).inv ≫ (Z' ⊗ Z) ⊴ₗ h := by
      rw [MonoidalLeftAction.tensor_actionHomRight, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, h3, Category.assoc, Category.assoc, Category.assoc,
      MonoidalLeftAction.actionUnitIso_hom_naturality,
      MonoidalLeftAction.action_exchange_assoc]
  rw [conj, conj, ← Category.assoc, ← Φ.map_comp, h1, Φ.map_comp, Category.assoc,
    t.naturality_right_assoc, ← Γ.map_comp, h2, Γ.map_comp, Category.assoc, Category.assoc]

/-- The morphism `conj` of `Z` at `U ⊙ₗ n` is the morphism `conj` of `Z ⊗ U` for the shifted
family, after inserting a coevaluation of `U`. -/
theorem conj_shift (U U' Z Z' : 𝒞) [ExactPairing U U'] [ExactPairing Z Z'] (n : N) :
    Φ.map (αₗ (Z' ⊗ Z) U n).hom ≫ t.conj Z Z' (U ⊙ₗ n) =
      Φ.map (coendPushRight U U' Z' Z ⊵ₗ n ≫ (αₗ U ((U' ⊗ Z') ⊗ (Z ⊗ U)) n).hom) ≫
        (t.shift U).conj (Z ⊗ U) (U' ⊗ Z') n := by
  have hA : (αₗ (Z' ⊗ Z) U n).hom ≫ (αₗ Z' Z (U ⊙ₗ n)).hom =
      ((α_ Z' Z U).hom ⊵ₗ n ≫ (αₗ Z' (Z ⊗ U) n).hom) ≫ Z' ⊴ₗ (αₗ Z U n).hom := by
    rw [Category.assoc, MonoidalLeftAction.associator_actionHom]
  have hB := coendPushRight_actionHomLeft U U' Z' Z n
  have hC := coendInsert_actionHomLeft_evaluation U U' Z Z' n
  calc Φ.map (αₗ (Z' ⊗ Z) U n).hom ≫ t.conj Z Z' (U ⊙ₗ n)
      = Φ.map ((α_ Z' Z U).hom ⊵ₗ n ≫ (αₗ Z' (Z ⊗ U) n).hom) ≫ t.app Z' ((Z ⊗ U) ⊙ₗ n) ≫
          Γ.map (Z' ⊴ₗ (αₗ Z U n).hom ≫ (αₗ Z' Z (U ⊙ₗ n)).inv ≫ ε_ Z Z' ⊵ₗ (U ⊙ₗ n) ≫
            (λₗ (U ⊙ₗ n)).hom) := by
        rw [conj, ← Category.assoc, ← Φ.map_comp, hA, Φ.map_comp, Category.assoc,
          t.naturality_right_assoc, ← Γ.map_comp]
    _ = Φ.map ((α_ Z' Z U).hom ⊵ₗ n ≫ (αₗ Z' (Z ⊗ U) n).hom) ≫ t.app Z' ((Z ⊗ U) ⊙ₗ n) ≫
          Γ.map (coendInsert U U' Z' ⊵ₗ ((Z ⊗ U) ⊙ₗ n) ≫
            (αₗ U (U' ⊗ Z') ((Z ⊗ U) ⊙ₗ n)).hom ≫
              U ⊴ₗ ((αₗ (U' ⊗ Z') (Z ⊗ U) n).inv ≫ ε_ (Z ⊗ U) (U' ⊗ Z') ⊵ₗ n ≫
                (λₗ n).hom)) := by
        rw [hC]
    _ = _ := by
        symm
        change Φ.map (coendPushRight U U' Z' Z ⊵ₗ n ≫ (αₗ U ((U' ⊗ Z') ⊗ (Z ⊗ U)) n).hom) ≫
          Φ.map (U ⊴ₗ (αₗ (U' ⊗ Z') (Z ⊗ U) n).hom) ≫
            (Φ.map (αₗ U (U' ⊗ Z') ((Z ⊗ U) ⊙ₗ n)).inv ≫
              t.app (U ⊗ (U' ⊗ Z')) ((Z ⊗ U) ⊙ₗ n) ≫
                Γ.map (αₗ U (U' ⊗ Z') ((Z ⊗ U) ⊙ₗ n)).hom) ≫
              Γ.map (U ⊴ₗ ((αₗ (U' ⊗ Z') (Z ⊗ U) n).inv ≫ ε_ (Z ⊗ U) (U' ⊗ Z') ⊵ₗ n ≫
                (λₗ n).hom)) = _
        have hΦ : Φ.map (coendPushRight U U' Z' Z ⊵ₗ n ≫ (αₗ U ((U' ⊗ Z') ⊗ (Z ⊗ U)) n).hom) ≫
            Φ.map (U ⊴ₗ (αₗ (U' ⊗ Z') (Z ⊗ U) n).hom) ≫
              Φ.map (αₗ U (U' ⊗ Z') ((Z ⊗ U) ⊙ₗ n)).inv =
            Φ.map ((α_ Z' Z U).hom ⊵ₗ n ≫ (αₗ Z' (Z ⊗ U) n).hom) ≫
              Φ.map (coendInsert U U' Z' ⊵ₗ ((Z ⊗ U) ⊙ₗ n)) := by
          rw [← Φ.map_comp, ← Φ.map_comp, ← Φ.map_comp]
          congr 1
          simpa only [Category.assoc] using hB
        simp only [Category.assoc]
        rw [reassoc_of% hΦ, t.naturality_left_assoc, ← Γ.map_comp, ← Γ.map_comp]

variable (D : AveragingDatum 𝒞)

/-- The morphism `Φ (A ⊙ₗ n) ⟶ Γ n` out of the coend `A`, given on the part `gen' ⊗ gen`. -/
def theta (n : N) : Φ.obj (D.pt ⊙ₗ n) ⟶ Γ.obj n :=
  Φ.map (D.π ⊵ₗ n) ≫ t.conj D.gen D.gen' n

/-- On the part `Z' ⊗ Z` of the coend, the morphism `theta` is the morphism `conj`, provided
the coend is universal after the functor `X ↦ Φ (X ⊙ₗ n)`. -/
theorem ι_theta {n : N} (hΦ : D.IsUniversalFor (MonoidalLeftAction.actionRight 𝒞 n ⋙ Φ))
    (Z Z' : 𝒞) [ExactPairing Z Z'] :
    Φ.map (D.ι Z Z' ⊵ₗ n) ≫ t.theta D n = t.conj Z Z' n :=
  hΦ (Γ.obj n) (fun W W' _ => t.conj W W' n)
    (fun Z₁ Z₁' W W' _ _ f => t.conj_dinatural Z₁ Z₁' W W' f n) Z Z'

/-- The morphisms `theta` are natural in `n`. -/
theorem theta_naturality {n n' : N} (h : n ⟶ n') :
    Φ.map (D.pt ⊴ₗ h) ≫ t.theta D n' = t.theta D n ≫ Γ.map h := by
  rw [theta, theta, ← Category.assoc, ← Φ.map_comp, MonoidalLeftAction.action_exchange,
    Φ.map_comp, Category.assoc, t.conj_naturality, Category.assoc]

/-- The average of a family: insert the coend by the central section, and apply `theta`. -/
def avg (n : N) : Φ.obj n ⟶ Γ.obj n :=
  Φ.map ((λₗ n).inv ≫ D.s ⊵ₗ n) ≫ t.theta D n

/-- The average of a family is natural in `n`. -/
theorem avg_naturality {n n' : N} (h : n ⟶ n') :
    Φ.map h ≫ t.avg D n' = t.avg D n ≫ Γ.map h := by
  have h1 : h ≫ (λₗ n').inv ≫ D.s ⊵ₗ n' = ((λₗ n).inv ≫ D.s ⊵ₗ n) ≫ D.pt ⊴ₗ h := by
    rw [Category.assoc, ← MonoidalLeftAction.action_exchange,
      ← MonoidalLeftAction.actionUnitIso_inv_naturality_assoc]
  rw [avg, avg, ← Category.assoc, ← Φ.map_comp, h1, Φ.map_comp, Category.assoc,
    t.theta_naturality, Category.assoc]

/-- Averaging commutes with composition with a natural transformation of the target. -/
theorem avg_postcomp {Γ' : N ⥤ L} (b : Γ ⟶ Γ') (n : N) :
    (t.postcomp b).avg D n = t.avg D n ≫ b.app n := by
  simp only [avg, theta, conj, postcomp_app, Category.assoc, NatTrans.naturality]

/-- The average of the family of a natural transformation is that transformation. -/
theorem avg_ofNatTrans (φ : Φ ⟶ Γ) (n : N) :
    (ofNatTrans (𝒞 := 𝒞) φ).avg D n = φ.app n := by
  have h1 : D.π ≫ ε_ D.gen D.gen' = D.ε := by
    rw [← D.ι_ε D.gen D.gen', D.π_ι_assoc]
  have h2 : (λₗ n).inv ≫ D.s ⊵ₗ n ≫ D.π ⊵ₗ n ≫ (αₗ D.gen' D.gen n).hom ≫
      (αₗ D.gen' D.gen n).inv ≫ ε_ D.gen D.gen' ⊵ₗ n ≫ (λₗ n).hom = 𝟙 n := by
    rw [Iso.hom_inv_id_assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
      ← MonoidalLeftAction.comp_actionHomLeft_assoc, Category.assoc, h1, D.s_ε,
      MonoidalLeftAction.id_actionHomLeft, Category.id_comp, Iso.inv_hom_id]
  simp only [avg, theta, conj, ofNatTrans_app]
  rw [← φ.naturality, ← Φ.map_comp_assoc, ← Φ.map_comp_assoc, ← Φ.map_comp_assoc]
  simp only [Category.assoc]
  rw [h2, Φ.map_id, Category.id_comp]

/-- The average of the family shifted by `U` is the average of the family at `U ⊙ₗ n`: the
section of the counit is central. -/
theorem avg_shift (U U' : 𝒞) [ExactPairing U U'] (n : N)
    (hΦ : D.IsUniversalFor (MonoidalLeftAction.actionRight 𝒞 (U ⊙ₗ n) ⋙ Φ))
    (hΦU : D.IsUniversalFor
      (MonoidalLeftAction.actionRight 𝒞 n ⋙ MonoidalLeftAction.actionLeft N U ⋙ Φ)) :
    (t.shift U).avg D n = t.avg D (U ⊙ₗ n) := by
  have key : Φ.map (αₗ D.pt U n).hom ≫ t.theta D (U ⊙ₗ n) =
      Φ.map ((D.β.β U).hom ⊵ₗ n ≫ (αₗ U D.pt n).hom) ≫ (t.shift U).theta D n := by
    apply D.map_hom_ext (tensorRight U ⋙ MonoidalLeftAction.actionRight 𝒞 n ⋙ Φ)
    change Φ.map ((D.ι D.gen D.gen' ▷ U) ⊵ₗ n) ≫ Φ.map (αₗ D.pt U n).hom ≫
        t.theta D (U ⊙ₗ n) =
      Φ.map ((D.ι D.gen D.gen' ▷ U) ⊵ₗ n) ≫
        Φ.map ((D.β.β U).hom ⊵ₗ n ≫ (αₗ U D.pt n).hom) ≫ (t.shift U).theta D n
    have h1 : (D.ι D.gen D.gen' ▷ U) ⊵ₗ n ≫ (αₗ D.pt U n).hom =
        (αₗ (D.gen' ⊗ D.gen) U n).hom ≫ D.ι D.gen D.gen' ⊵ₗ (U ⊙ₗ n) := by
      rw [MonoidalLeftAction.whiskerRight_actionHomLeft, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    have h2 : (D.ι D.gen D.gen' ▷ U) ⊵ₗ n ≫ (D.β.β U).hom ⊵ₗ n ≫ (αₗ U D.pt n).hom =
        (coendPushRight U U' D.gen' D.gen ⊵ₗ n ≫
          (αₗ U ((U' ⊗ D.gen') ⊗ (D.gen ⊗ U)) n).hom) ≫
            U ⊴ₗ (D.ι (D.gen ⊗ U) (U' ⊗ D.gen') ⊵ₗ n) := by
      rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, D.ι_β U U' D.gen D.gen',
        MonoidalLeftAction.comp_actionHomLeft_assoc,
        MonoidalLeftAction.whiskerLeft_actionHomLeft, Category.assoc, Category.assoc,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h3 : Φ.map (U ⊴ₗ (D.ι (D.gen ⊗ U) (U' ⊗ D.gen') ⊵ₗ n)) ≫ (t.shift U).theta D n =
        (t.shift U).conj (D.gen ⊗ U) (U' ⊗ D.gen') n :=
      (t.shift U).ι_theta D hΦU (D.gen ⊗ U) (U' ⊗ D.gen')
    have h2' : Φ.map ((D.ι D.gen D.gen' ▷ U) ⊵ₗ n) ≫
        Φ.map ((D.β.β U).hom ⊵ₗ n ≫ (αₗ U D.pt n).hom) =
        Φ.map (coendPushRight U U' D.gen' D.gen ⊵ₗ n ≫
          (αₗ U ((U' ⊗ D.gen') ⊗ (D.gen ⊗ U)) n).hom) ≫
            Φ.map (U ⊴ₗ (D.ι (D.gen ⊗ U) (U' ⊗ D.gen') ⊵ₗ n)) := by
      rw [← Φ.map_comp, ← Φ.map_comp, h2]
    have e1 : Φ.map ((D.ι D.gen D.gen' ▷ U) ⊵ₗ n) ≫ Φ.map (αₗ D.pt U n).hom ≫
        t.theta D (U ⊙ₗ n) =
        Φ.map (αₗ (D.gen' ⊗ D.gen) U n).hom ≫ t.conj D.gen D.gen' (U ⊙ₗ n) := by
      rw [← Φ.map_comp_assoc, h1, Φ.map_comp_assoc, t.ι_theta D hΦ]
    have e3 : Φ.map ((D.ι D.gen D.gen' ▷ U) ⊵ₗ n) ≫
        Φ.map ((D.β.β U).hom ⊵ₗ n ≫ (αₗ U D.pt n).hom) ≫ (t.shift U).theta D n =
        Φ.map (coendPushRight U U' D.gen' D.gen ⊵ₗ n ≫
          (αₗ U ((U' ⊗ D.gen') ⊗ (D.gen ⊗ U)) n).hom) ≫
            (t.shift U).conj (D.gen ⊗ U) (U' ⊗ D.gen') n :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (fun x => x ≫ (t.shift U).theta D n) h2').trans
          ((Category.assoc _ _ _).trans
            (congrArg (fun x => Φ.map (coendPushRight U U' D.gen' D.gen ⊵ₗ n ≫
              (αₗ U ((U' ⊗ D.gen') ⊗ (D.gen ⊗ U)) n).hom) ≫ x) h3)))
    exact e1.trans ((t.conj_shift U U' D.gen D.gen' n).trans e3.symm)
  have h4 : (λₗ (U ⊙ₗ n)).inv ≫ D.s ⊵ₗ (U ⊙ₗ n) =
      ((λ_ U).inv ≫ D.s ▷ U) ⊵ₗ n ≫ (αₗ D.pt U n).hom := by
    have hu : (λ_ U).inv ⊵ₗ n ≫ (αₗ (𝟙_ 𝒞) U n).hom = (λₗ (U ⊙ₗ n)).inv := by
      rw [← cancel_epi ((λ_ U).hom ⊵ₗ n), MonoidalLeftAction.hom_inv_actionHomLeft_assoc,
        MonoidalLeftAction.leftUnitor_actionHom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    rw [MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.whiskerRight_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [reassoc_of% hu]
  have h5 : ((ρ_ U).inv ≫ U ◁ D.s) ⊵ₗ n ≫ (αₗ U D.pt n).hom =
      U ⊴ₗ ((λₗ n).inv ≫ D.s ⊵ₗ n) := by
    have hu : (ρ_ U).inv ⊵ₗ n ≫ (αₗ U (𝟙_ 𝒞) n).hom = U ⊴ₗ (λₗ n).inv := by
      rw [← cancel_epi ((ρ_ U).hom ⊵ₗ n), MonoidalLeftAction.hom_inv_actionHomLeft_assoc,
        MonoidalLeftAction.rightUnitor_actionHom, Category.assoc,
        ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id,
        MonoidalLeftAction.actionHomRight_id, Category.comp_id]
    rw [MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.whiskerLeft_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [reassoc_of% hu, MonoidalLeftAction.actionHomRight_comp]
  have h6 : ((λ_ U).inv ≫ D.s ▷ U) ≫ (D.β.β U).hom = (ρ_ U).inv ≫ U ◁ D.s := by
    rw [Category.assoc, D.s_β, Iso.inv_hom_id_assoc]
  have e1 : t.avg D (U ⊙ₗ n) = Φ.map (((λ_ U).inv ≫ D.s ▷ U) ⊵ₗ n) ≫
      Φ.map ((D.β.β U).hom ⊵ₗ n ≫ (αₗ U D.pt n).hom) ≫ (t.shift U).theta D n := by
    rw [avg, h4, Φ.map_comp_assoc]
    exact congrArg (fun x => Φ.map (((λ_ U).inv ≫ D.s ▷ U) ⊵ₗ n) ≫ x) key
  have e2 : Φ.map (((λ_ U).inv ≫ D.s ▷ U) ⊵ₗ n) ≫
      Φ.map ((D.β.β U).hom ⊵ₗ n ≫ (αₗ U D.pt n).hom) =
      Φ.map (U ⊴ₗ ((λₗ n).inv ≫ D.s ⊵ₗ n)) := by
    rw [← Φ.map_comp, ← MonoidalLeftAction.comp_actionHomLeft_assoc, h6, h5]
  exact (e1.trans ((Category.assoc _ _ _).symm.trans
    (congrArg (fun x => x ≫ (t.shift U).theta D n) e2))).symm

end Average

end ActionFamily

end CatLib.TensorCategory
