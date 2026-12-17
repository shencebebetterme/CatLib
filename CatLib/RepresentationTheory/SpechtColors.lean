/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:32:49 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.Specialization
public import CatLib.RepresentationTheory.SpechtProjector

/-! # Simultaneous Young projectors on words in a finite alphabet

The symmetric group on the alphabet permutes the colors. The symmetric
group on positions acts by precomposing the coloring with the permutation.
These actions commute, including their extensions to the group algebras.
-/

@[expose] public section
noncomputable section
namespace CatLib.Specht
open Equiv PartitionDiagram
open scoped MonoidAlgebra

abbrev Colors (k : Type) (n r : ℕ) := (Fin r → Fin n) → k

variable (k : Type) [Field k] (n r : ℕ)

def placeAction : Representation k (Perm (Fin r)) (Colors k n r) where
  toFun σ := {
    toFun := fun v x => v (x ∘ σ)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

abbrev colors := (colorAction k n (Fin r)).asAlgebraHom
abbrev places := (placeAction k n r).asAlgebraHom

variable {k n r}

@[simp] theorem colors_apply (g : Perm (Fin n)) (v : Colors k n r) (x : Fin r → Fin n) :
    colors k n r (MonoidAlgebra.of k _ g) v x = v (g.symm ∘ x) := by
  rw [colors,Representation.asAlgebraHom_of]
  rfl

@[simp] theorem places_apply (g : Perm (Fin r)) (v : Colors k n r) (x : Fin r → Fin n) :
    places k n r (MonoidAlgebra.of k _ g) v x = v (x ∘ g) := by
  rw [places,Representation.asAlgebraHom_of]
  rfl

theorem actions_commute (a : k[Perm (Fin n)]) (b : k[Perm (Fin r)]) :
    colors k n r a * places k n r b = places k n r b * colors k n r a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,add_mul,mul_add,hx,hy]
  | single g t =>
    rw [MonoidAlgebra.single_eq_algebraMap_mul_of,← Algebra.smul_def,map_smul,
      smul_mul_assoc,mul_smul_comm]
    congr 1
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add,add_mul,mul_add,hx,hy]
    | single h u =>
      rw [MonoidAlgebra.single_eq_algebraMap_mul_of,← Algebra.smul_def,map_smul,
        smul_mul_assoc,mul_smul_comm]
      congr 1
      apply LinearMap.ext
      intro v
      funext x
      simp only [Module.End.mul_apply,colors_apply,places_apply,Function.comp_assoc]

variable (k) [CharZero k]

def joint (p : Nat.Partition n) (q : Nat.Partition r) : Module.End k (Colors k n r) :=
  colors k n r (projector k p) * places k n r (projector k q)

theorem joint_idem (p : Nat.Partition n) (q : Nat.Partition r) :
    joint k p q * joint k p q = joint k p q := by
  rw [joint,← mul_assoc,mul_assoc (colors _ _ _ _),← actions_commute,← mul_assoc,
    ← map_mul,projector_idem,mul_assoc,← map_mul,projector_idem]

end CatLib.Specht
