/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:38:33 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.Bracketings
public import CatLib.HopfAlgebra.Quantum.SL2.TensorNaturality

/-! # Testing associator compatibility on the three generators -/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo.Summand
open QuantumSL2.Generators.Summand (tensorObj tensorMap tensorAssoc tensorAssoc_naturality)
open CategoryTheory Limits
open MonoidalCategory hiding tensorObj
set_option maxHeartbeats 1200000

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)
local notation "P" => project hq
local notation "T" => tensorModules hq
local notation "Q" => Quotient hq

/-- Test an equality after composing with all maps from the alcove modules. -/
theorem alcove_ext (F : Q ⥤ Q) [F.Additive] {X : Summand hq} {Y : Q}
    {f g : F.obj ((P).obj X) ⟶ Y}
    (t : ∀ (a : Weight) (x : alcove hq a ⟶ X),
      F.map ((P).map x) ≫ f = F.map ((P).map x) ≫ g) :
    f = g := by
  apply Semisimple.map_ext_simple F (semisimple hq _)
  intro i u
  obtain ⟨a,rfl⟩ := (simpleEquiv hq).surjective i
  obtain ⟨x,hx⟩ := (P).map_surjective (X := alcove hq a) (Y := X) ((repIso hq a).inv ≫ u)
  apply (cancel_epi (F.map (repIso hq a).inv)).mp
  rw [← Category.assoc, ← Category.assoc, ← F.map_comp, ← hx, t]

variable (X Y Z : Summand hq)

def quantumPath :
    ((P).obj X ⊗ (P).obj Y) ⊗ (P).obj Z ⟶ (P).obj (tensorObj X (tensorObj Y Z)) :=
  ((T) X Y).hom ▷ (P).obj Z ≫ ((T) (tensorObj X Y) Z).hom ≫ (P).map (tensorAssoc X Y Z).hom

def gradedPath :
    ((P).obj X ⊗ (P).obj Y) ⊗ (P).obj Z ⟶ (P).obj (tensorObj X (tensorObj Y Z)) :=
  (α_ _ _ _).hom ≫ (P).obj X ◁ ((T) Y Z).hom ≫ ((T) X (tensorObj Y Z)).hom

variable {X Y Z} {X' Y' Z' : Summand hq}

theorem quantumPath_natural (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (((P).map f ⊗ₘ (P).map g) ⊗ₘ (P).map h) ≫ quantumPath hq X' Y' Z' =
      quantumPath hq X Y Z ≫ (P).map (tensorMap f (tensorMap g h)) := by
  unfold quantumPath
  rw [tensorHom_comp_whiskerRight_assoc, tensorModules_naturality,
    ← whiskerRight_comp_tensorHom_assoc, ← Category.assoc (_ ⊗ₘ _),
    tensorModules_naturality, Category.assoc, ← (P).map_comp, tensorAssoc_naturality]
  simp only [Category.assoc, Functor.map_comp]

theorem gradedPath_natural (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (((P).map f ⊗ₘ (P).map g) ⊗ₘ (P).map h) ≫ gradedPath hq X' Y' Z' =
      gradedPath hq X Y Z ≫ (P).map (tensorMap f (tensorMap g h)) := by
  unfold gradedPath
  rw [associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc, tensorModules_naturality,
    ← whiskerLeft_comp_tensorHom_assoc, tensorModules_naturality]
  simp only [Category.assoc]

private theorem third_slot
    (a b : Weight) (Z : Summand hq)
    (h : ∀ c, quantumPath hq (alcove hq a) (alcove hq b) (alcove hq c) =
      gradedPath hq (alcove hq a) (alcove hq b) (alcove hq c)) :
    quantumPath hq (alcove hq a) (alcove hq b) Z = gradedPath hq (alcove hq a) (alcove hq b) Z := by
  apply alcove_ext hq (tensorLeft (V hq a ⊗ V hq b)) (X := Z)
  intro c u
  have e := quantumPath_natural hq (𝟙 (alcove hq a)) (𝟙 (alcove hq b)) u
  have m := gradedPath_natural hq (𝟙 (alcove hq a)) (𝟙 (alcove hq b)) u
  simp only [CategoryTheory.Functor.map_id,id_tensorHom_id] at e m
  rw [h, id_tensorHom] at e
  rw [id_tensorHom] at m
  exact e.trans m.symm

private theorem last_slots
    (a : Weight) (Y Z : Summand hq)
    (h : ∀ b c, quantumPath hq (alcove hq a) (alcove hq b) (alcove hq c) =
      gradedPath hq (alcove hq a) (alcove hq b) (alcove hq c)) :
    quantumPath hq (alcove hq a) Y Z = gradedPath hq (alcove hq a) Y Z := by
  apply alcove_ext hq (tensorLeft (V hq a) ⋙ tensorRight ((P).obj Z)) (X := Y)
  intro b g
  have e := quantumPath_natural hq (𝟙 (alcove hq a)) g (𝟙 Z)
  have m := gradedPath_natural hq (𝟙 (alcove hq a)) g (𝟙 Z)
  simp only [CategoryTheory.Functor.map_id,id_tensorHom,tensorHom_id] at e m
  rw [third_slot hq a b Z (h b)] at e
  exact e.trans m.symm

/-- Naturality and the trace quotient's Schur generators reduce the
associator diagram on all summands to the threefold products of Weyl modules. -/
theorem associativity_of_alcove
    (h : ∀ a b c, quantumPath hq (alcove hq a) (alcove hq b) (alcove hq c) =
      gradedPath hq (alcove hq a) (alcove hq b) (alcove hq c)) (X Y Z : Summand hq) :
    quantumPath hq X Y Z = gradedPath hq X Y Z := by
  apply alcove_ext hq (tensorRight ((P).obj Y) ⋙ tensorRight ((P).obj Z)) (X := X)
  intro a f
  have e := quantumPath_natural hq f (𝟙 Y) (𝟙 Z)
  have m := gradedPath_natural hq f (𝟙 Y) (𝟙 Z)
  simp only [CategoryTheory.Functor.map_id,tensorHom_id] at e m
  rw [last_slots hq a Y Z (h a)] at e
  exact e.trans m.symm

end CatLib.VerlindeTwo.Summand
