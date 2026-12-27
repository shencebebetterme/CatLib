/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.Affine.Presentation
public import CatLib.HopfAlgebra.Quantum.SerreExpansion

@[expose] public section
namespace CatLib.QuantumGroup.QuantumAffine

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ}

/-- Two fixed modes satisfy the quantum Serre relation. The symmetrization over equal
modes reduces to a factorial times CatLib's iterated bracket. -/
theorem serre_x (s : ℤˣ) {i j : I} (hij : i ≠ j) (a b : ℤ) :
    serre (qPow C q i) ((-C.A i j).toNat) (x C q s i a) (x C q s j b) = 0 := by
  have h := mk_eq_of_rel (C := C) (q := q)
    (u := freeSerre C q s i j (m := C.serreExp i j) (fun _ => a) b) (v := 0)
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr
      ⟨s, i, j, fun _ => a, b, hij, rfl, rfl⟩)
  have hse : C.serreExp i j = (-C.A i j).toNat + 1 := by
    have := C.offDiag_nonpos i j hij
    unfold CartanDatum.serreExp
    omega
  rw [map_zero, hse] at h
  let m := (-C.A i j).toNat + 1
  have key : mk C q (freeSerre C q s i j (m := m) (fun _ => a) b) =
      (m.factorial : ℂ) • ((-1 : ℂ) ^ m •
        serre (qPow C q i) ((-C.A i j).toNat) (x C q s i a) (x C q s j b)) := by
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
    simp [m]
  rw [key] at h
  simpa [smul_eq_zero, Nat.factorial_ne_zero] using h

end CatLib.QuantumGroup.QuantumAffine
