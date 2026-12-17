/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:34:42 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.TripleEdgeTerms
public import CatLib.HopfAlgebra.Quantum.WeylSpecialization
public import CatLib.HopfAlgebra.Quantum.WeylInverse

/-! # Specialization of the middle triple-edge identity

The four families of generic expressions lift to the integral form
before specialization. The specialized expressions describe the
composition of two forward reflections and a single inverse reflection.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.Triple
open Finset
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] (D : Datum k ι) (i : ι) (s : Half)
local notation "q" => D.param i

def twiceOffDP (j : ι) (n : ℕ) : Specialized D :=
  let z := n * D.mult i j
  let r : k := match s with | .pos => -weight q (-1) | .neg => 1
  r^z • ∑ b ∈ range (z+1), (-weight q 1)^b •
    (reflectedDP D j s i (z-b) * reflectedDP D j s j n * reflectedDP D j s i b)

def twiceSelfDP (j : ι) (n : ℕ) : Specialized D :=
  match s with
  | .pos => (-weight q (1+n))^n •
      (reflectedDP D j .neg i n * reflectedTorusInv D j i ^ n)
  | .neg => (-weight q (-1+n))^n •
      (reflectedDP D j .pos i n * reflectedTorus D j i ^ n)

def inverseOffDP (j : ι) (n : ℕ) : Specialized D :=
  let z := n * D.mult i j
  let r : k := match s with | .pos => -weight q (-1) | .neg => 1
  r^z • reverseAdjoint D s i z (dp D s j n) z

def inverseSelfDP (n : ℕ) : Specialized D :=
  match s with
  | .pos => (-weight q (1+n))^n • (specialize D (torus D i) ^ n * dp D .neg i n)
  | .neg => (-weight q (-1+n))^n • (specialize D (torusInv D i) ^ n * dp D .pos i n)

variable {i j : ι}

theorem twiceOff_spec (hij : i ≠ j) (n : ℕ) :
    Specializes (twiceOff D i s j n) (twiceOffDP D i s j n) := by
  cases s <;> simp only [twiceOff, twiceOffDP, one_pow, one_smul]
  · apply Specializes.signedWeight
    exact Specializes.sum fun b _ =>
      (((Specializes.off D hij.symm .pos _).mul (Specializes.self D j .pos n)).mul
        (Specializes.off D hij.symm .pos b)).signedWeight i 1 b
  · exact Specializes.sum fun b _ =>
      (((Specializes.off D hij.symm .neg _).mul (Specializes.self D j .neg n)).mul
        (Specializes.off D hij.symm .neg b)).signedWeight i 1 b

theorem twiceSelf_spec (hij : i ≠ j) (n : ℕ) :
    Specializes (twiceSelf D i s j n) (twiceSelfDP D i s j n) := by
  cases s <;> simp only [twiceSelf, twiceSelfDP, reflectedTorus, reflectedTorusInv,
    ite_eq_right hij.symm]
  · exact ((Specializes.off D hij.symm .neg n).mul (((Specializes.torusInv D i).mul
      ((Specializes.torusInv D j).pow (D.mult j i))).pow n)).signedWeight i (1+n) n
  · exact ((Specializes.off D hij.symm .pos n).mul (((Specializes.torus D i).mul
      ((Specializes.torus D j).pow (D.mult j i))).pow n)).signedWeight i (-1+n) n

theorem inverseOff_spec (i j : ι) (n : ℕ) :
    Specializes (reverseOff D i s j n) (inverseOffDP D i s j n) := by
  cases s <;> simp only [reverseOff, inverseOffDP, reverseAdjoint, sub_self, zero_add,
    one_pow, one_smul]
  · apply Specializes.signedWeight
    exact Specializes.sum fun b _ =>
      (((Specializes.power D .pos i b).mul (Specializes.power D .pos j n)).mul
        (Specializes.power D .pos i _)).signedWeight i 1 b
  · exact Specializes.sum fun b _ =>
      (((Specializes.power D .neg i b).mul (Specializes.power D .neg j n)).mul
        (Specializes.power D .neg i _)).signedWeight i 1 b

theorem inverseSelf_spec (i : ι) (n : ℕ) :
    Specializes (reverseSelf D i s n) (inverseSelfDP D i s n) := by
  cases s
  · exact (((Specializes.torus D i).pow n).mul
      (Specializes.power D .neg i n)).signedWeight i (1+n) n
  · exact (((Specializes.torusInv D i).pow n).mul
      (Specializes.power D .pos i n)).signedWeight i (-1+n) n

theorem specialize_identity (hij : i ≠ j) {n : ℕ} (h : tripleEdgeIdentity D s i j n) :
    let z := n * D.mult j i
    (∑ b ∈ range (z+1), (-weight (D.param j) 1)^b •
      (twiceOffDP D i s j (z-b) * twiceSelfDP D i s j n * twiceOffDP D i s j b)) =
      ∑ b ∈ range (z+1), (-weight (D.param j) 1)^b •
        (inverseOffDP D i s j b * inverseSelfDP D i s n * inverseOffDP D i s j (z-b)) := by
  unfold tripleEdgeIdentity at h
  refine Specializes.eq ?_ ?_ h
  · exact Specializes.sum fun b _ =>
      (((twiceOff_spec D s hij _).mul (twiceSelf_spec D s hij n)).mul
        (twiceOff_spec D s hij b)).signedWeight j 1 b
  · exact Specializes.sum fun b _ =>
      (((inverseOff_spec D s i j b).mul (inverseSelf_spec D s i n)).mul
        (inverseOff_spec D s i j _)).signedWeight j 1 b

end CatLib.QuantumGroup.Lusztig.Triple
