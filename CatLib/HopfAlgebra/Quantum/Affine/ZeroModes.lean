/-
Copyright 2026 Anthropic PBC. Apache-2.0.
The proof of the zero mode Serre relation is adapted from quantum-topology 4934c65.
-/
module

public import CatLib.HopfAlgebra.Quantum.Affine.ModeSerre
public import CatLib.HopfAlgebra.Quantum.DividedPowerCoefficients
public import CatLib.HopfAlgebra.Quantum.LatticeDatum

/-!
# The finite quantum group inside the current presentation

Specializing all modes to zero gives CatLib's integral Serre polynomial,
with one identical summand for each permutation. This yields an algebra
map from the finite Drinfeld–Jimbo presentation.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup

variable {I : Type*}

/-- The lattice in which each simple root is a basis vector. -/
def Datum.rootLattice {k : Type*} [Field k] (D : Datum k I) : LatticeDatum D (I →₀ ℤ) where
  root i := Finsupp.single i 1
  pairing := D.rootPairing
  compatible i j := by simp [CartanDatum.rootPairing]

namespace QuantumAffine

variable (D : Datum ℂ I)

theorem integralQuantumInteger_param (i : I) (n : ℤ) :
    integralQuantumInteger (D.param i) n = quantumInteger ℂ (D.param i) n := by
  have h (m : ℕ) : integralQuantumInteger (D.param i) m = quantumInteger ℂ (D.param i) m :=
    (integralQuantumInteger_natCast _ _).trans (Lusztig.choose_one D i m)
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact h m
  · rw [integralQuantumInteger_neg, quantumInteger_neg, h]


/-- At zero modes the symmetrized current relation implies the integral quantum Serre relation. -/
theorem serre_x_zero (s : ℤˣ) {i j : I} (hij : i ≠ j) :
    serre (D.param i) (D.mult i j) (x D.toCartanDatum D.q s i 0) (x D.toCartanDatum D.q s j 0) = 0 :=
  serre_x s hij 0 0

/-- The Drinfeld–Jimbo generators at mode zero. -/
def zeroGenerator : Generator I → QuantumAffine D.toCartanDatum D.q
  | .K i => k D.toCartanDatum D.q 1 i
  | .Kinv i => k D.toCartanDatum D.q (-1) i
  | .E i => x D.toCartanDatum D.q 1 i 0
  | .F i => x D.toCartanDatum D.q (-1) i 0

theorem zeroRelations : Relations D (zeroGenerator D) where
  inv_right i := k_mul_k_neg 1 i
  inv_left i := by simpa [zeroGenerator] using k_mul_k_neg (C := D.toCartanDatum) (q := D.q) (-1) i
  torus i j := k_mul_k_comm i j
  pos i j := by
    simpa [zeroGenerator, Datum.w, Datum.param, qPow, weight] using
      k_mul_x (C := D.toCartanDatum) (q := D.q) 1 i j 0
  neg i j := by
    simpa [zeroGenerator, Datum.w, Datum.param, qPow, weight] using
      k_mul_x (C := D.toCartanDatum) (q := D.q) (-1) i j 0
  comm i := by
    simpa [zeroGenerator, Datum.coeff, Datum.param, qPow] using
      x_zero_commutator (C := D.toCartanDatum) (q := D.q) i
  cross i j h := x_mul_x_of_ne h 0 0
  serreE _ _ h := serre_x_zero D 1 h
  serreF _ _ h := serre_x_zero D (-1) h

/-- The canonical algebra homomorphism from the finite quantum group. -/
def zeroModes : U D →ₐ[ℂ] QuantumAffine D.toCartanDatum D.q :=
  QuantumGroup.lift D (zeroGenerator D) (zeroRelations D)

@[simp] theorem zeroModes_gen (a : Generator I) :
    zeroModes D (gen D a) = zeroGenerator D a :=
  lift_gen _ _ _ _

end QuantumAffine
end CatLib.QuantumGroup
