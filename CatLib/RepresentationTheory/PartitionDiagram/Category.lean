/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:06:34 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.GluingLaws
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # The linear partition category at parameter t

An object before additive and idempotent completion is a finite row. The
morphisms have a basis indexed by partitions of the two boundary rows.
Composition deletes each internal block for the scalar `t`.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory

variable {k : Type*} [CommRing k]

abbrev Diagrams (k : Type*) [CommRing k] (A B : Type) := Setoid (A ⊕ B) →₀ k

variable {A B C D : Type} [Finite A] [Finite B] [Finite C] [Finite D] (t : k)

/-- Linear extension of the gluing rule, in the order of categorical composition. -/
def glue : Diagrams k A B →ₗ[k] Diagrams k B C →ₗ[k] Diagrams k A C :=
  Finsupp.linearCombination k fun P => Finsupp.linearCombination k fun Q =>
    Finsupp.single (compose P Q) (t ^ loops P Q)

omit [Finite A] [Finite B] [Finite C] in
theorem glue_single (P : Setoid (A ⊕ B)) (Q : Setoid (B ⊕ C)) (a b : k) :
    glue t (Finsupp.single P a) (Finsupp.single Q b) =
      Finsupp.single (compose P Q) (a * b * t ^ loops P Q) := by
  simp [glue, Finsupp.linearCombination_single, Finsupp.smul_single, mul_assoc]

theorem glue_id_left (f : Diagrams k A B) :
    glue t (Finsupp.single (graph (Equiv.refl A)) 1) f = f := by
  induction f using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add _ _ h j => rw [map_add, h, j]
  | single P a => simp [glue_single, (id_comp P).1, (id_comp P).2]

theorem glue_id_right (f : Diagrams k A B) :
    glue t f (Finsupp.single (graph (Equiv.refl B)) 1) = f := by
  induction f using Finsupp.induction_linear with
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add _ _ h j => rw [map_add, LinearMap.add_apply, h, j]
  | single P a => simp [glue_single, (comp_id P).1, (comp_id P).2]

theorem glue_assoc (f : Diagrams k A B) (g : Diagrams k B C) (h : Diagrams k C D) :
    glue t (glue t f g) h = glue t f (glue t g h) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add _ _ i j => simp only [map_add, LinearMap.add_apply, i, j]
  | single P a =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add _ _ i j => simp only [map_add, LinearMap.add_apply, i, j]
    | single Q b =>
      induction h using Finsupp.induction_linear with
      | zero => simp
      | add _ _ i j => simp only [map_add, i, j]
      | single S c =>
        have wt := congrArg (fun i => t ^ i) (assoc P Q S).1
        simp only [pow_add] at wt
        simp only [glue_single, (assoc P Q S).2]
        congr 1
        calc
          _ = (a*b*c) * (t ^ loops P Q * t ^ loops (compose P Q) S) := by ac_rfl
          _ = _ := by rw [wt]; ac_rfl

/-- A finite set indexing tensor factors of the generating object. -/
structure Row {k : Type*} [CommRing k] (t : k) where
  carrier : Type
  [fintype : Fintype carrier]

attribute [instance] Row.fintype
instance : CoeSort (Row t) Type := ⟨Row.carrier⟩

instance : Category (Row t) where
  Hom X Y := Diagrams k X Y
  id X := Finsupp.single (graph (Equiv.refl X)) 1
  comp f g := glue t f g
  id_comp := glue_id_left t
  comp_id := glue_id_right t
  assoc := glue_assoc t

instance : Preadditive (Row t) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Diagrams k X Y))
  add_comp X Y Z f f' g := by
    change Diagrams k X Y at f f'
    change glue t ((f : Diagrams k X Y) + f') g = glue t f g + glue t f' g
    rw [map_add, LinearMap.add_apply]
  comp_add X Y Z f g g' := by
    change Diagrams k Y Z at g g'
    change glue t f ((g : Diagrams k Y Z) + g') = glue t f g + glue t f g'
    rw [map_add]

instance : Linear k (Row t) where
  homModule X Y := inferInstanceAs (Module k (Diagrams k X Y))
  smul_comp X Y Z a f g := by
    change Diagrams k X Y at f
    change glue t (a • (f : Diagrams k X Y)) g = a • glue t f g
    rw [map_smul, LinearMap.smul_apply]
  comp_smul X Y Z f a g := by
    change Diagrams k Y Z at g
    change glue t f (a • (g : Diagrams k Y Z)) = a • glue t f g
    rw [map_smul]

variable {t} {X Y Z : Row t}

def diagram (P : Setoid (X ⊕ Y)) : X ⟶ Y := Finsupp.single P 1

theorem diagram_comp (P : Setoid (X ⊕ Y)) (Q : Setoid (Y ⊕ Z)) :
    diagram P ≫ diagram Q = t ^ loops P Q • diagram (compose P Q) := by
  change glue t (Finsupp.single P 1) (Finsupp.single Q 1) =
    t ^ loops P Q • (Finsupp.single (compose P Q) (1 : k))
  simp [glue_single, Finsupp.smul_single]

def relabel (e : X ≃ Y) : X ⟶ Y := diagram (graph e)

@[simp] theorem relabel_comp (e : X ≃ Y) (f : Y ≃ Z) :
    relabel e ≫ relabel f = relabel (e.trans f) := by
  simp [relabel, diagram_comp, (graph_comp e f).1, (graph_comp e f).2]

@[simp] theorem relabel_refl (X : Row t) : relabel (Equiv.refl X) = 𝟙 X := rfl

/-- Change the labels of a row by a bijection. -/
def relabelIso (e : X ≃ Y) : X ≅ Y where
  hom := relabel e
  inv := relabel e.symm
  hom_inv_id := by rw [relabel_comp, Equiv.self_trans_symm, relabel_refl]
  inv_hom_id := by rw [relabel_comp, Equiv.symm_trans_self, relabel_refl]

end CatLib.PartitionDiagram
