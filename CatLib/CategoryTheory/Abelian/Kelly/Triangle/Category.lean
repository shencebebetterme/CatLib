/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 16:04:56 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Finite.Coherence
public import Mathlib.RingTheory.Noetherian.Basic


/-! # A two-object linear category over a base ring and its algebra

The source has scalar endomorphisms and the target has endomorphisms
in R. The arrows from the source to the target form R itself. There
are no nonzero arrows back.
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Triangle
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
open Sketch

open ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts

open CatLib.Kelly.Finite

variable (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]

inductive Vertex (k R : Type u) : Type u
  | src
  | tgt

abbrev S : Vertex k R := .src
abbrev T : Vertex k R := .tgt

variable {k R}
namespace Vertex

def hom : Vertex k R → Vertex k R → Type u
  | .src, .src => k
  | .src, .tgt => R
  | .tgt, .src => PUnit.{u+1}
  | .tgt, .tgt => R

def unit : ∀ A : Vertex k R, hom A A
  | .src => (1 : k)
  | .tgt => (1 : R)

def mul : ∀ A B C : Vertex k R, hom A B → hom B C → hom A C
  | .src, .src, .src => fun (a b : k) => a * b
  | .src, .src, .tgt => fun (a : k) (b : R) => algebraMap k R a * b
  | .src, .tgt, .src => fun _ _ => (0 : k)
  | .src, .tgt, .tgt => fun (a b : R) => a * b
  | .tgt, .src, .src => fun _ _ => PUnit.unit
  | .tgt, .src, .tgt => fun _ _ => (0 : R)
  | .tgt, .tgt, .src => fun _ _ => PUnit.unit
  | .tgt, .tgt, .tgt => fun (a b : R) => a * b

instance : SmallCategory (Vertex k R) where
  Hom := hom
  id := unit
  comp {A B C} := mul A B C
  id_comp := by rintro (_|_) (_|_) f <;> simp [hom,unit,mul]; cases f; rfl
  comp_id := by rintro (_|_) (_|_) f <;> simp [hom,unit,mul]; cases f; rfl
  assoc := by rintro (_|_) (_|_) (_|_) (_|_) f g h <;> simp [hom,mul,mul_assoc]

@[instance_reducible] def group : ∀ A B : Vertex k R, AddCommGroup (hom A B)
  | .src, .src => inferInstanceAs (AddCommGroup k)
  | .src, .tgt => inferInstanceAs (AddCommGroup R)
  | .tgt, .src => inferInstanceAs (AddCommGroup PUnit.{u+1})
  | .tgt, .tgt => inferInstanceAs (AddCommGroup R)

instance : Preadditive (Vertex k R) where
  homGroup := group
  add_comp := by
    rintro (_|_) (_|_) (_|_) f g h
    all_goals first | change k at f | change R at f | change PUnit.{u+1} at f
    all_goals first | change k at h | change R at h | change PUnit.{u+1} at h
    · exact add_mul (f : k) g h
    · exact (congrArg (· * (h : R)) (map_add (algebraMap k R) f g)).trans (add_mul _ _ _)
    · exact (zero_add (0 : k)).symm
    · exact add_mul (f : R) g h
    · rfl
    · exact (zero_add (0 : R)).symm
    · rfl
    · exact add_mul (f : R) g h
  comp_add := by
    rintro (_|_) (_|_) (_|_) f g h
    all_goals first | change k at f | change R at f | change PUnit.{u+1} at f
    · exact mul_add (f : k) g h
    · exact mul_add (algebraMap k R f) g h
    · exact (zero_add (0 : k)).symm
    · exact mul_add (f : R) g h
    · rfl
    · exact (zero_add (0 : R)).symm
    · rfl
    · exact mul_add (f : R) g h

@[instance_reducible] def moduleHom : ∀ A B : Vertex k R, Module k (A ⟶ B)
  | .src, .src => inferInstanceAs (Module k k)
  | .src, .tgt => inferInstanceAs (Module k R)
  | .tgt, .src => inferInstanceAs (Module k PUnit.{u+1})
  | .tgt, .tgt => inferInstanceAs (Module k R)

instance : Linear k (Vertex k R) where
  homModule := moduleHom
  smul_comp := by
    rintro (_|_) (_|_) (_|_) a f g
    all_goals first | change k at f | change R at f | change PUnit.{u+1} at f
    all_goals first | change k at g | change R at g | change PUnit.{u+1} at g
    · exact mul_assoc a (f : k) g
    · change algebraMap k R (a * f) * g = a • (algebraMap k R f * (g : R))
      rw [map_mul,mul_assoc,Algebra.smul_def]
    · exact (smul_zero a : a • (0 : k) = 0).symm
    · exact smul_mul_assoc a (f : R) g
    · rfl
    · exact (smul_zero a : a • (0 : R) = 0).symm
    · rfl
    · exact smul_mul_assoc a (f : R) g
  comp_smul := by
    rintro (_|_) (_|_) (_|_) f a g
    all_goals first | change k at f | change R at f | change PUnit.{u+1} at f
    · exact mul_smul_comm a (f : k) g
    · exact mul_smul_comm a (algebraMap k R f) g
    · exact (smul_zero a : a • (0 : k) = 0).symm
    · exact mul_smul_comm a (f : R) g
    · rfl
    · exact (smul_zero a : a • (0 : R) = 0).symm
    · rfl
    · exact mul_smul_comm a (f : R) g

end Vertex

end CatLib.Kelly.Triangle
