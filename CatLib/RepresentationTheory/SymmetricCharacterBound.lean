/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:27:30 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations
public import Mathlib.RepresentationTheory.Character
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # An upper bound on irreducible symmetric group representations

Characters factor through the cycle partition. Orthogonality therefore
bounds the number of simple classes by the number of partitions, without
needing a choice of representative of each cycle type.
-/

@[expose] public section
noncomputable section
namespace CatLib.Specht
open CategoryTheory Equiv
open scoped Classical
variable {k : Type} [Field k] {n : ℕ}
local notation "G" => Perm (Fin n)

def cycleShape (g : G) : Nat.Partition n :=
  Equiv.cast (congrArg Nat.Partition (Fintype.card_fin n)) g.partition

theorem cycleShape_eq_iff (g h : G) : cycleShape g = cycleShape h ↔ IsConj g h := by
  rw [Perm.partition_eq_of_isConj]
  unfold cycleShape
  rw [Equiv.apply_eq_iff_eq]

/-- Extend the character by zero on any unused cycle shapes. -/
def classFunction (X : FDRep k (G)) : Nat.Partition n → k :=
  Function.extend cycleShape X.character 0

theorem classFunction_shape (X : FDRep k (G)) (g : G) :
    classFunction X (cycleShape g) = X.character g := by
  have h : X.character.FactorsThrough cycleShape := by
    intro a b e
    obtain ⟨t,rfl⟩ := isConj_iff.mp ((cycleShape_eq_iff a b).mp e)
    exact (FDRep.char_conj X a t).symm
  exact h.extend_apply 0 g

/-- Pair with a character by averaging on permutations. -/
def testCharacter (X : FDRep k (G)) : Module.Dual k (Nat.Partition n → k) where
  toFun f := (Nat.card (G) : k)⁻¹ * ∑ g : G, f (cycleShape g) * X.character g⁻¹
  map_add' f g := by simp [add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' a f := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,← Finset.mul_sum]
    rw [mul_left_comm]

variable [CharZero k] [IsAlgClosed k]

theorem orthogonal_characters (i j : SimpleClass (FDRep k (G))) :
    testCharacter i.rep (classFunction j.rep) = if j = i then 1 else 0 := by
  let : Invertible (Nat.card (G) : k) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  change (Nat.card (G) : k)⁻¹ * ∑ g : G, classFunction j.rep (cycleShape g) * i.rep.character g⁻¹ = _
  simp only [classFunction_shape, FDRep.char_orthonormal]
  simp [← SimpleClass.of_eq_iff]

theorem independent_characters :
    LinearIndependent k (fun i : SimpleClass (FDRep k (G)) => classFunction i.rep) := by
  refine LinearIndependent.of_pairwise_dual_eq_zero_one _ (fun i => testCharacter i.rep) ?_ ?_
  · intro i j h
    rw [orthogonal_characters,ite_eq_right (Ne.symm h)]
  · intro i
    rw [orthogonal_characters,ite_eq_left rfl]

variable (k n) in
theorem card_simple_le :
    Nat.card (SimpleClass (FDRep k (G))) ≤ Nat.card (Nat.Partition n) := by
  let := (independent_characters (k := k) (n := n)).finite
  let fs := Fintype.ofFinite (SimpleClass (FDRep k (G)))
  simpa only [Nat.card_eq_fintype_card,Module.finrank_pi] using
    (independent_characters (k := k) (n := n)).fintype_card_le_finrank

end CatLib.Specht
