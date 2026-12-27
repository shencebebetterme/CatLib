/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.LinearAlgebra.IntegralForm.PresentationCharacters
public import CatLib.LinearAlgebra.IntegralForm.ParityVanishing
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Binary nullity and nontrivial parity phases

The kernel rank is a group invariant. The nontriviality of the phase on
the kernel admits an integral divisibility test.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntegralForm

open Matrix

variable {ι G : Type*} [Fintype ι] [AddCommGroup G] {A : Matrix ι ι ℤ}
  {φ : (ι → ℤ) →+ G}

/-- The binary nullity of a symmetric presentation counts the independent
homomorphisms of the presented group into `ℤ/2`. -/
theorem finrank_addMonoidHom_zmod_two (hA : A.IsSymm) (h : A.Presents φ) :
    Module.finrank (ZMod 2) (G →+ ZMod 2) = Module.finrank (ZMod 2) (parityKernel A) := by
  have hdim := (h.zmodHomEquiv 2).finrank_eq
  rw [show Aᵀ = A from hA] at hdim
  exact hdim

/-- A vector with even image under a symmetric matrix and value not divisible by four is the
same as a vector in the kernel modulo two on which `i ^ (v A v)` is not one. -/
theorem exists_parityForm_ne_one_iff (hA : A.IsSymm) :
    (∃ x ∈ parityKernel A, parityForm A x ≠ 1) ↔
      ∃ y : ι → ℤ, (∀ i, (2 : ℤ) ∣ (A *ᵥ y) i) ∧ ¬(4 : ℤ) ∣ y ⬝ᵥ (A *ᵥ y) := by
  have hone : ∀ y : ι → ℤ, parityWeight A y = 1 ↔ (4 : ℤ) ∣ y ⬝ᵥ (A *ᵥ y) := fun y => by
    exact Complex.isPrimitiveRoot_I.zpow_eq_one_iff_dvd _
  refine ⟨fun ⟨x, hx, hne⟩ => ⟨parityVec x, fun i => even_iff_two_dvd.1 (mem_parityKernel.1 hx i),
    fun h => hne ((hone _).2 h)⟩, fun ⟨y, hy, h4⟩ => ⟨fun i => (y i : ZMod 2), ?_, ?_⟩⟩
  · simp only [parityKernel, LinearMap.mem_ker, mulVecLin_apply]
    funext i
    rw [Pi.zero_apply, ← (ZMod.intCast_zmod_eq_zero_iff_dvd ((A *ᵥ y) i) 2).2 (hy i)]
    simp [mulVec, dotProduct]
  · obtain ⟨w, hw⟩ := exists_eq_parityVec_add y
    change y = parityVec (fun i => (y i : ZMod 2)) + (2 : ℤ) • w at hw
    rw [parityForm, ← parityWeight_add_two_smul hA _ w, ← hw]
    exact fun h => h4 ((hone y).1 h)

end CatLib.IntegralForm
