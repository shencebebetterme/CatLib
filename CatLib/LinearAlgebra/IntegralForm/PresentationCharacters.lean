/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.LinearAlgebra.IntegralForm.Presentation
public import Mathlib.Algebra.Module.ZMod

/-! # Characters of an integral presentation

The transpose kernel computes the characters with values in any cyclic group.
-/

@[expose] public section
noncomputable section
namespace Matrix

open scoped Matrix

variable {ι G : Type*} [Fintype ι] [AddCommGroup G] {A : Matrix ι ι ℤ}
  {φ : (ι → ℤ) →+ G}

/-- A character modulo `m` is determined by its values on the generators, subject to
the relations of the presentation. -/
def Presents.zmodHomEquiv (hφ : A.Presents φ) (m : ℕ) :
    (G →+ ZMod m) ≃ₗ[ZMod m] LinearMap.ker (Aᵀ.map (Int.cast : ℤ → ZMod m)).mulVecLin := by
  classical
  let res : (G →+ ZMod m) →+ (ι → ZMod m) :=
    { toFun := fun f i => f (φ (Pi.single i 1))
      map_zero' := rfl
      map_add' := fun f g => rfl }
  have hval : ∀ (f : G →+ ZMod m) (v : ι → ℤ), f (φ v) = ∑ i, (v i : ZMod m) * res f i := by
    intro f v
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_zsmul]
    exact Finset.sum_congr rfl fun i _ => zsmul_eq_mul _ _
  let K := LinearMap.ker (Aᵀ.map (Int.cast : ℤ → ZMod m)).mulVecLin
  have hmem : ∀ c : ι → ZMod m, c ∈ K ↔
      ∀ u, ∑ i, (((A *ᵥ u) i : ℤ) : ZMod m) * c i = 0 := by
    intro c
    simp only [K, LinearMap.mem_ker, mulVecLin_apply, funext_iff, Pi.zero_apply]
    refine ⟨fun h u => ?_, fun h j => ?_⟩
    · calc ∑ i, (((A *ᵥ u) i : ℤ) : ZMod m) * c i
          = ∑ j, (u j : ZMod m) * (Aᵀ.map Int.cast *ᵥ c) j := by
            simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_mul,
              Finset.mul_sum, Matrix.map_apply]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
              rw [Matrix.transpose_apply]; ring
        _ = 0 := Finset.sum_eq_zero fun j _ => by rw [h j, mul_zero]
    · have hj := h (Pi.single j 1)
      rw [mulVec_single_one] at hj
      simpa [mulVec, dotProduct, Matrix.col_apply, Matrix.transpose_apply] using hj
  let res' : (G →+ ZMod m) →ₗ[ZMod m] K :=
    LinearMap.codRestrict K (res.toZModLinearMap m) fun f => (hmem _).2 fun u => by
      show ∑ i, _ * res f i = 0
      rw [← hval, (hφ.ker _).2 ⟨u, rfl⟩, map_zero]
  refine LinearEquiv.ofBijective res' ⟨fun f g h => ?_, fun c => ?_⟩
  · refine AddMonoidHom.ext fun a => ?_
    obtain ⟨v, rfl⟩ := hφ.surjective a
    have h' : res f = res g := congrArg Subtype.val h
    rw [hval, hval, h']
  · let f : (ι → ℤ) →+ ZMod m :=
      { toFun := fun v => ∑ i, (v i : ZMod m) * c.1 i
        map_zero' := by simp
        map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib] }
    have hf : φ.ker ≤ f.ker := fun v hv => by
      obtain ⟨u, rfl⟩ := (hφ.ker v).1 hv
      exact (hmem _).1 c.2 u
    refine ⟨φ.liftOfSurjective hφ.surjective ⟨f, hf⟩, Subtype.ext (funext fun i => ?_)⟩
    show φ.liftOfSurjective hφ.surjective ⟨f, hf⟩ (φ (Pi.single i 1)) = c.1 i
    rw [AddMonoidHom.liftOfSurjective]
    refine (AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _).trans ?_
    simp [f, Pi.single_apply]

end Matrix
