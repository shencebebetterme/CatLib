/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:34:51 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Density.Presentation
public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.ExtensionMonoidal
public import CatLib.CategoryTheory.Monoidal.TensorNerve.MapCons


/-! # The balancing projection from the unextended tensor product
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Density
open CategoryTheory Category Limits MonoidalCategory CatLib.ModuleObjects.Balanced
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C] [HasCokernels C]
  [Module.Finite k K] [Module.Projective k K]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
open CatLib.TensorNerve
open CategoryTheory.Functor.OplaxMonoidal

variable {n : ℕ}

/-- The word of underlying objects. -/
abbrev ground (X : Fin n → ModuleObjects k K C) : Fin n → C := fun i => (X i).obj

/-- The whole interval of a tuple, bracketed from the right. -/
abbrev word {A : Type*} [Category* A] [MonoidalCategory A] (X : Fin n → A) :=
  ((tuples A n).functor.obj X).edge (bot_le : ⊥ ≤ ⊤)

/-- Present a diagram of module objects by freely extending all letters. -/
def presentWord : {n : ℕ} → (X : Fin n → ModuleObjects k K C) →
    Diagram.image (extension k K C) ((tuples C n).functor.obj (ground X)) ⟶
      (tuples (ModuleObjects k K C) n).functor.obj X
  | 0, _ => (emptyIso _).inv
  | n+1, X => (mapCons (extension k K C) (X 0).obj
      ((tuples C n).functor.obj (ground (fun i => X i.succ)))).inv ≫
    consMap (π (X 0)) (presentWord (fun i => X i.succ))

def cover (X : Fin n → ModuleObjects k K C) :
    free (word (ground X)) ⟶ word X := (presentWord X).app (bot_le : ⊥ ≤ ⊤)

theorem cover_zero (X : Fin 0 → ModuleObjects k K C) :
    cover X = 𝟙 (𝟙_ (ModuleObjects k K C)) := by
  have h := (presentWord X).unit (0 : Fin 1)
  change (CategoryTheory.Functor.LaxMonoidal.ε (extension k K C) ≫
    (extension k K C).map (𝟙 _)) ≫ cover X = 𝟙 _ at h
  erw [extension_ε, CategoryTheory.Functor.map_id, id_comp, id_comp] at h
  exact h

theorem cover_succ (X : Fin (n+1) → ModuleObjects k K C) :
    cover X = δ (extension k K C) (X 0).obj (word (ground (fun i => X i.succ))) ≫
      (π (X 0) ⊗ₘ cover (fun i => X i.succ)) := by
  change (mapCons (extension k K C) (X 0).obj
      ((tuples C n).functor.obj (ground (fun i => X i.succ)))).inv.app (bot_le : ⊥ ≤ ⊤) ≫
    (π (X 0) ⊗ₘ cover (fun i => X i.succ)) = _
  rw [mapCons_inv]

/-- Iterated balanced quotient, including insertion of the ground unit in degree zero. -/
def quotient (X : Fin n → ModuleObjects k K C) : word (ground X) ⟶ (word X).obj :=
  gen k K _ ≫ hom (cover X)

theorem quotient_zero (X : Fin 0 → ModuleObjects k K C) :
    quotient X = gen k K (𝟙_ C) := by
  rw [quotient, cover_zero, hom_id]
  exact comp_id _

theorem quotient_succ (X : Fin (n+1) → ModuleObjects k K C) :
    quotient X = (X 0).obj ◁ quotient (fun i => X i.succ) ≫ q (X 0) (word (fun i => X i.succ)) := by
  rw [quotient, cover_succ, hom_comp]
  erw [extension_δ_assoc, q_tensorHom, tensorHom_comp_tensorHom_assoc, gen_π, id_tensorHom]
  rfl

theorem quotient_one (X : Fin 1 → ModuleObjects k K C) :
    quotient X = rightGen (X 0) (𝟙_ C) := by
  rw [quotient_succ, quotient_zero]
  rfl

/-- Positive-arity projections remain epic under any right exact functor.
In degree zero the map is the generator of the free unit. -/
theorem quotient_epi {D : Type*} [Category* D] [Preadditive D]
    (H : C ⥤ D) [H.Additive] [PreservesFiniteColimits H]
    (X : Fin (n+1) → ModuleObjects k K C) : Epi (H.map (quotient X)) := by
  induction n generalizing H with
  | zero =>
    rw [quotient_one]
    infer_instance
  | succ n ih =>
    rw [quotient_succ, H.map_comp]
    have : Epi (H.map ((X 0).obj ◁ quotient (fun i => X i.succ))) :=
      ih (tensorLeft (X 0).obj ⋙ H) (fun i => X i.succ)
    infer_instance

end CatLib.ModuleObjects.Density
