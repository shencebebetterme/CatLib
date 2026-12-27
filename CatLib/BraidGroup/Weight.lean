/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Braid/LabelledExponent.
-/
module

public import CatLib.BraidGroup.Garside.Invariants

@[expose] public section

/-! # Tracking weights of labelled strands along a braid -/

namespace CatLib.ArtinBraid
open GroupOn
variable {ι : Type*} {n : ℕ}

/-- The step of a generator on labellings with a counter: the labels of the two positions of
the letter `i` are exchanged and the counter grows by the weight of the crossing. -/
def weightStep (φ : ι → ι → ℤ) (i : Fin (n - 1)) : Equiv.Perm ((Fin n → ι) × ℤ) where
  toFun x := (x.1 ∘ endpointPerm n (σ i),
    x.2 + φ (x.1 ⟨i.val, by omega⟩) (x.1 ⟨i.val + 1, by omega⟩))
  invFun x := (x.1 ∘ endpointPerm n (σ i),
    x.2 - φ (x.1 ⟨i.val + 1, by omega⟩) (x.1 ⟨i.val, by omega⟩))
  left_inv x := by
    refine Prod.ext ?_ ?_
    · funext k
      simp [endpointPerm_σ_eq_swap]
    · simp only [Function.comp_apply, endpointPerm_σ_apply_left, endpointPerm_σ_apply_right]
      ring
  right_inv x := by
    refine Prod.ext ?_ ?_
    · funext k
      simp [endpointPerm_σ_eq_swap]
    · simp only [Function.comp_apply, endpointPerm_σ_apply_left, endpointPerm_σ_apply_right]
      ring

/-- The step of a generator, applied. -/
theorem weightStep_apply (φ : ι → ι → ℤ) (i : Fin (n - 1)) (lab : Fin n → ι) (z : ℤ) :
    weightStep φ i (lab, z) = (lab ∘ endpointPerm n (σ i),
      z + φ (lab ⟨i.val, by omega⟩) (lab ⟨i.val + 1, by omega⟩)) :=
  rfl

/-- The step of the inverse of a generator, applied. -/
theorem weightStep_inv_apply (φ : ι → ι → ℤ) (i : Fin (n - 1)) (lab : Fin n → ι) (z : ℤ) :
    (weightStep φ i)⁻¹ (lab, z) = (lab ∘ endpointPerm n (σ i),
      z - φ (lab ⟨i.val + 1, by omega⟩) (lab ⟨i.val, by omega⟩)) :=
  rfl

/-- The steps of two letters that are not neighbours commute. -/
theorem weightStep_comm (φ : ι → ι → ℤ) (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    weightStep φ j * weightStep φ i = weightStep φ i * weightStep φ j := by
  ext ⟨lab, z⟩ : 1
  have hi0 : endpointPerm n (σ j) ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ :=
    endpointPerm_σ_apply_of_ne j _ (by simp only; omega) (by simp only; omega)
  have hi1 : endpointPerm n (σ j) ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩ :=
    endpointPerm_σ_apply_of_ne j _ (by simp only; omega) (by simp only; omega)
  have hj0 : endpointPerm n (σ i) ⟨j.val, by omega⟩ = ⟨j.val, by omega⟩ :=
    endpointPerm_σ_apply_of_ne i _ (by simp only; omega) (by simp only; omega)
  have hj1 : endpointPerm n (σ i) ⟨j.val + 1, by omega⟩ = ⟨j.val + 1, by omega⟩ :=
    endpointPerm_σ_apply_of_ne i _ (by simp only; omega) (by simp only; omega)
  have hperm : ∀ k, endpointPerm n (σ i) (endpointPerm n (σ j) k) =
      endpointPerm n (σ j) (endpointPerm n (σ i) k) := fun k =>
    congrArg (fun p : Equiv.Perm (Fin n) => p k) (by simpa only [map_mul] using congrArg (endpointPerm n) (σ_comm (i := i) (j := j) h))
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, weightStep_apply, weightStep_apply,
    weightStep_apply, weightStep_apply]
  refine Prod.ext ?_ ?_
  · funext k
    exact congrArg lab (hperm k)
  · simp only [Function.comp_apply, hi0, hi1, hj0, hj1]
    ring

/-- The steps of two neighbouring letters satisfy the braid relation. -/
theorem weightStep_braid (φ : ι → ι → ℤ) (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    weightStep φ i * weightStep φ j * weightStep φ i =
      weightStep φ j * weightStep φ i * weightStep φ j := by
  ext ⟨lab, z⟩ : 1
  have hj : (⟨j.val, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ := Fin.ext h.symm
  have hj' : (⟨j.val + 1, by omega⟩ : Fin n) = ⟨i.val + 2, by omega⟩ :=
    Fin.ext (by simp only; omega)
  have ji0 : endpointPerm n (σ j) ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ :=
    endpointPerm_σ_apply_of_ne j _ (by simp only; omega) (by simp only; omega)
  have ji1 : endpointPerm n (σ j) ⟨i.val + 1, by omega⟩ = ⟨i.val + 2, by omega⟩ :=
    Fin.ext (by rw [endpointPerm_σ_apply_val]; simp only; split_ifs ; omega)
  have ji2 : endpointPerm n (σ j) ⟨i.val + 2, by omega⟩ = ⟨i.val + 1, by omega⟩ :=
    Fin.ext (by rw [endpointPerm_σ_apply_val]; simp only; split_ifs <;> omega)
  have ii2 : endpointPerm n (σ i) ⟨i.val + 2, by omega⟩ = ⟨i.val + 2, by omega⟩ :=
    endpointPerm_σ_apply_of_ne i _ (by simp only; omega) (by simp only; omega)
  have hperm : ∀ k, endpointPerm n (σ i) (endpointPerm n (σ j) (endpointPerm n (σ i) k)) =
      endpointPerm n (σ j) (endpointPerm n (σ i) (endpointPerm n (σ j) k)) := fun k =>
    congrArg (fun p : Equiv.Perm (Fin n) => p k) (by simpa only [map_mul] using congrArg (endpointPerm n) (σ_braid (i := i) (j := j) h))
  simp only [Equiv.Perm.mul_apply, weightStep_apply]
  refine Prod.ext ?_ ?_
  · funext k
    exact congrArg lab (hperm k)
  · simp only [Function.comp_apply, hj, hj', endpointPerm_σ_apply_left, endpointPerm_σ_apply_right, ji0, ji1,
      ji2, ii2]
    ring

/-- The homomorphism from the braid group to the opposite of the group of permutations of the
labellings with a counter that sends a generator to its step: the braid of a word acts by the
steps of its letters, the first letter first. -/
def weightHom (φ : ι → ι → ℤ) (n : ℕ) : GroupOn n →* (Equiv.Perm ((Fin n → ι) × ℤ))ᵐᵒᵖ :=
  GroupOn.lift (fun i => MulOpposite.op (weightStep φ i))
    (fun i j h => by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, weightStep_comm φ i j h])
    (fun i j h => by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
        ← MulOpposite.op_mul, ← mul_assoc, ← mul_assoc, weightStep_braid φ i j h])

end CatLib.ArtinBraid
