/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:06:43 +08:00
-/
module

public import Mathlib.Algebra.Lie.Sl2
public import CatLib.LieTheory.SerreRelations
public import CatLib.HopfAlgebra.Quantum.Cartan.Datum

/-! # Lowering and raising nonzero weight vectors

A primitive vector killed by some power of the lowering operator has
nonnegative integral weight. This local form of the string argument applies
to Serre's presentation before its finite dimensionality has been established.
-/

@[expose] public section

namespace CatLib.Serre

open LieModule Module

section
variable (k : Type*) [CommRing k] [IsDomain k] [CharZero k]
  {L M : Type*} [LieRing L] [LieAlgebra k L] [AddCommGroup M] [Module k M]
  [LieRingModule L M] [LieModule k L M] [IsTorsionFree k M]
  {h e f : L} {x : M} {n : ℤ}

/-- The raising operator cannot kill a negative-weight vector if its
descending string terminates. -/
theorem lie_e_ne_zero_of_neg (t : IsSl2Triple h e f)
    (hfin : ∃ d : ℕ, (toEnd k L M f ^ d) x = 0)
    (hx : x ≠ 0) (hwt : ⁅h, x⁆ = n • x) (hn : n < 0) : ⁅e, x⁆ ≠ 0 := by
  intro hex
  have P : t.HasPrimitiveVectorWith x (n : k) :=
    ⟨hx, by rw [Int.cast_smul_eq_zsmul, hwt], hex⟩
  obtain ⟨d, hd, hd'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hx hfin
  have eq := P.lie_e_pow_succ_toEnd_f d
  rw [hd', lie_zero, eq_comm, smul_eq_zero_iff_left hd, mul_eq_zero, sub_eq_zero] at eq
  have heq := eq.resolve_left (Nat.cast_add_one_ne_zero d)
  have : n = (d : ℤ) := Int.cast_injective (α := k) (by simpa using heq)
  exact hn.not_ge (this.symm ▸ Int.natCast_nonneg d)

/-- The lowering operator cannot kill a positive-weight vector if its
ascending string terminates. -/
theorem lie_f_ne_zero_of_pos (t : IsSl2Triple h e f)
    (hfin : ∃ d : ℕ, (toEnd k L M e ^ d) x = 0)
    (hx : x ≠ 0) (hwt : ⁅h, x⁆ = n • x) (hn : 0 < n) : ⁅f, x⁆ ≠ 0 :=
  lie_e_ne_zero_of_neg k t.symm hfin hx (n := -n)
    (by rw [neg_lie, hwt, neg_smul]) (neg_lt_zero.mpr hn)

end

variable {I : Type*} (k : Type*) [Field k] [CharZero k]
  (C : QuantumGroup.CartanDatum I)

/-- A nonzero vector of nonzero weight ensures that the three generators
satisfy the nondegeneracy condition in Mathlib's definition. -/
theorem IsSerreFamily.sl2Triple_of_weight {L : Type*} [LieRing L] [LieAlgebra k L]
    {H E F : I → L} (s : IsSerreFamily (Matrix.of C.A) L H E F) (i : I)
    {x : L} {n : ℤ} (hx : x ≠ 0) (hwt : ⁅H i, x⁆ = n • x) (hn : n ≠ 0) :
    IsSl2Triple (H i) (E i) (F i) := by
  refine ⟨?_, s.lie_E_F_self i, ?_, ?_⟩
  · intro hz
    rw [hz, zero_lie, eq_comm, ← Int.cast_smul_eq_zsmul k, smul_eq_zero_iff_left hx,
      Int.cast_eq_zero] at hwt
    exact hn hwt
  · rw [s.lie_H_E, show Matrix.of C.A i i = 2 from C.diag i]
    simp [two_smul]
  · rw [s.lie_H_F, show Matrix.of C.A i i = 2 from C.diag i]
    simp [two_smul]

variable [DecidableEq I]

/-- A simple negative generator lowers every nonzero positive-weight vector. -/
theorem lie_genF_ne_zero_of_pos (i : I) {x : Matrix.ToLieAlgebra k (Matrix.of C.A)}
    {n : ℤ} (hx : x ≠ 0) (hwt : ⁅genH k (Matrix.of C.A) i, x⁆ = n • x) (hn : 0 < n) :
    ⁅genF k (Matrix.of C.A) i, x⁆ ≠ 0 := by
  have ht := IsSerreFamily.sl2Triple_of_weight k C isSerreFamily_gen i hx hwt hn.ne'
  exact lie_f_ne_zero_of_pos k ht (exists_ad_genE_pow_eq_zero i x) hx hwt hn

/-- A simple positive generator raises every nonzero negative-weight vector. -/
theorem lie_genE_ne_zero_of_neg (i : I) {x : Matrix.ToLieAlgebra k (Matrix.of C.A)}
    {n : ℤ} (hx : x ≠ 0) (hwt : ⁅genH k (Matrix.of C.A) i, x⁆ = n • x) (hn : n < 0) :
    ⁅genE k (Matrix.of C.A) i, x⁆ ≠ 0 := by
  have ht := IsSerreFamily.sl2Triple_of_weight k C isSerreFamily_gen i hx hwt hn.ne
  exact lie_e_ne_zero_of_neg k ht (exists_ad_genF_pow_eq_zero i x) hx hwt hn

end CatLib.Serre
