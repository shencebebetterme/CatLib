/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:07:38 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.Cartan.FiniteType
public import CatLib.LieTheory.Serre

/-! # Detecting the Cartan subalgebra and decreasing the root height

The positive definite form selects a simple root with matching signs in
the root and coroot coordinates. This works for disconnected diagrams and
does not require a classification or a dimension formula.
-/

@[expose] public section
noncomputable section
namespace CatLib.Serre
open QuantumGroup
variable {I k L : Type*} [Fintype I] [DecidableEq I] [Field k] [CharZero k]
    [LieRing L] [LieAlgebra k L]
    (C : CartanDatum I) (hc : C.IsFiniteType)
local notation "A" => Matrix.of C.A

include hc in
theorem height_step {μ : I → ℤ} (hne : μ ≠ 0) :
    ∃ i, (0 < C.toWeight μ i ∧
      ∑ j, ((μ - Pi.single i 1 : I → ℤ) j).natAbs < ∑ j, (μ j).natAbs) ∨
    (C.toWeight μ i < 0 ∧
      ∑ j, ((μ + Pi.single i 1 : I → ℤ) j).natAbs < ∑ j, (μ j).natAbs) := by
  obtain ⟨i,hi⟩ : ∃ i, 0 < μ i * (C.d i * C.toWeight μ i) := by
    by_contra! h
    exact (hc μ hne).not_ge (Finset.sum_nonpos (fun j _ => h j))
  have hd : (0 : ℤ) ≤ C.d i := Int.natCast_nonneg _
  refine ⟨i, ?_⟩
  rcases mul_pos_iff.mp hi with h|h
  · have hn := pos_of_mul_pos_right h.2 hd
    left
    refine ⟨hn, Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩⟩
    · by_cases e : j = i <;> simp [e]; omega
    · simp; omega
  · have hn : C.toWeight μ i < 0 :=
      lt_of_not_ge (fun h' => h.2.not_ge (mul_nonneg hd h'))
    right
    refine ⟨hn, Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩⟩
    · by_cases e : j = i <;> simp [e]; omega
    · simp; omega

include hc in
/-- The simple coroot coordinates of any Serre family with nonzero raising
operators are independent over a characteristic zero field. -/
theorem sum_smul_H_eq_zero {H E : I → L}
    (h : ∀ i j, ⁅H i, E j⁆ = C.A i j • E j)
    (he : ∀ i, E i ≠ 0) {c : I → k} (e : ∑ i, c i • H i = 0) : c = 0 := by
  have det : (A).det ≠ 0 := by
    intro hz
    obtain ⟨v,hv,ev⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    refine hv (hc.toWeight_injective ?_)
    rw [CartanDatum.toWeight_zero, ← ev]
    funext i
    simp [CartanDatum.toWeight_apply, Matrix.mulVec, dotProduct, mul_comm]
    rfl
  let f := Int.castRingHom k
  have hd : (f.mapMatrix (A)).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.mpr det
  by_contra hn
  apply hd
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  refine ⟨c,hn,?_⟩
  funext j
  have h0 := congrArg (fun x : L => ⁅x,E j⁆) e
  simp only [sum_lie, smul_lie, h, zero_lie, ← Int.cast_smul_eq_zsmul k,
    smul_smul, ← Finset.sum_smul] at h0
  exact (smul_eq_zero.mp h0).resolve_right (he j)

end CatLib.Serre
