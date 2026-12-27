/-
Copyright 2026 Anthropic PBC. Apache-2.0.
The proof of the zero mode Serre relation is adapted from quantum-topology 4934c65.
-/
module

public import CatLib.HopfAlgebra.Quantum.Affine.Presentation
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
    serre (D.param i) (D.mult i j) (x D.toCartanDatum D.q s i 0) (x D.toCartanDatum D.q s j 0) = 0 := by
  have h := mk_eq_of_rel (C := D.toCartanDatum) (q := D.q)
    (u := freeSerre D.toCartanDatum D.q s i j (m := D.toCartanDatum.serreExp i j) (fun _ => 0) 0) (v := 0)
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr
      ⟨s, i, j, fun _ => 0, 0, hij, rfl, rfl⟩)
  rw [map_zero, D.serreExp_eq hij] at h
  let m := D.mult i j + 1
  have key : mk D.toCartanDatum D.q (freeSerre D.toCartanDatum D.q s i j (m := m) (fun _ => 0) 0) =
      (m.factorial : ℂ) • ((-1 : ℂ) ^ m •
        serre (D.param i) (D.mult i j) (x D.toCartanDatum D.q s i 0) (x D.toCartanDatum D.q s j 0)) := by
    simp only [freeSerre, List.ofFn_const, List.take_replicate, List.drop_replicate,
      List.prod_replicate, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, map_sum, map_smul, map_mul, map_pow]
    congr 1
    rw [serre_expansion, Finset.smul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t ≤ m := Finset.mem_range_succ_iff.1 ht
    rw [show m + 1 - 1 - t = m - t by omega, smul_smul, quantumChoose_symm _ ht',
      min_eq_left (Nat.sub_le m t), Nat.sub_sub_self ht']
    refine congrArg₂ (fun a b => a • b) ?_ rfl
    have h₃ : (-1 : ℂ) ^ m = (-1) ^ (m - t) * (-1) ^ t := by
      rw [← pow_add, Nat.sub_add_cancel ht']
    rw [h₃, mul_assoc, ← mul_assoc ((-1 : ℂ) ^ t), ← pow_add, ← two_mul, pow_mul]
    simp [Datum.param, qPow, m]
  rw [key] at h
  simpa [smul_eq_zero, Nat.factorial_ne_zero] using h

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
