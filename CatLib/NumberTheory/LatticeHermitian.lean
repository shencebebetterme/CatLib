/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:38:06 +08:00
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Algebra.Module.Lattice
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.Algebraic.Integral

/-! # Integral Hermitian pairings on embedded number lattices

A common denominator for a finite generating family clears the
coordinates on the whole lattice. Its square clears the standard
Hermitian form, without choosing a basis of the lattice.
-/

@[expose] public section
noncomputable section
open Matrix NumberField Module
open scoped ComplexConjugate Classical
namespace Submodule
variable {ι K : Type*} [Fintype ι] [Field K] [NumberField K]

theorem exists_integral_coordinates {L : Submodule (𝓞 K) (ι → K)} (hf : L.FG) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ x ∈ L, ∀ i, IsIntegral ℤ ((d : K) * x i) := by
  have : Algebra.IsAlgebraic ℤ K := ⟨fun z =>
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic z)⟩
  obtain ⟨s,rfl⟩ := hf
  obtain ⟨d,hd,h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ
    ((s ×ˢ Finset.univ).image fun p : (ι → K) × ι => p.1 p.2)
  refine ⟨d,hd, fun x hx i => ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rw [← zsmul_eq_mul]
    exact h _ (Finset.mem_image.mpr ⟨(x,i), Finset.mem_product.mpr ⟨hx,Finset.mem_univ i⟩,rfl⟩)
  | zero => simpa using (isIntegral_zero : IsIntegral ℤ (0 : K))
  | add x y _ _ hx hy => rw [Pi.add_apply, mul_add]; exact hx.add hy
  | smul a x _ hx =>
    rw [Pi.smul_apply, Algebra.smul_def, mul_left_comm]
    exact a.isIntegral_coe.mul hx

end Submodule

namespace CatLib
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] {K : IntermediateField ℚ ℂ}

/-- The positive Hermitian pairing after clearing denominators by `d`. -/
def scaledChannelPairing (d : ℤ) (x y : ι → K) : ℂ :=
  (d : ℂ) ^ 2 * (star (fun i => (x i : ℂ)) ⬝ᵥ fun i => (y i : ℂ))

theorem scaledChannelPairing_symm (d : ℤ) (x y : ι → K) :
    conj (scaledChannelPairing d x y) = scaledChannelPairing d y x := by
  unfold scaledChannelPairing
  simp only [map_mul, map_pow, map_intCast]
  congr 1
  rw [show ∀ z : ℂ, conj z = star z from fun _ => rfl, star_dotProduct, star_star]

theorem scaledChannelPairing_unitary [DecidableEq ι] (d : ℤ) (x y : ι → K) {U : Matrix ι ι ℂ}
    (hu : U ∈ Matrix.unitaryGroup ι ℂ) {x' y' : ι → K}
    (hx : (fun i => (x' i : ℂ)) = U *ᵥ fun i => (x i : ℂ))
    (hy : (fun i => (y' i : ℂ)) = U *ᵥ fun i => (y i : ℂ)) :
    scaledChannelPairing d x' y' = scaledChannelPairing d x y := by
  rw [scaledChannelPairing, scaledChannelPairing, hx, hy, star_mulVec, dotProduct_mulVec,
    vecMul_vecMul, (show Uᴴ * U = 1 from Matrix.mem_unitaryGroup_iff'.mp hu), vecMul_one]

theorem exists_integral_channel_pairing [NumberField K] {L : Submodule (𝓞 K) (ι → K)}
    (hf : L.FG) (hc : ∀ z ∈ K, conj z ∈ K) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ x ∈ L, ∀ y ∈ L,
      scaledChannelPairing d x y ∈ K ∧ IsIntegral ℤ (scaledChannelPairing d x y) := by
  obtain ⟨d,hd,hi⟩ := Submodule.exists_integral_coordinates hf
  have h (x) (hx : x ∈ L) (i : ι) : IsIntegral ℤ ((d : ℂ) * (x i : ℂ)) := by
    have hi' := (isIntegral_algebraMap_iff (B := ℂ)).mpr (hi x hx i)
    rw [map_mul, map_intCast] at hi'
    exact hi'
  refine ⟨d,hd,fun x hx y hy => ?_⟩
  unfold scaledChannelPairing dotProduct
  simp only [Pi.star_apply, Complex.star_def, Finset.mul_sum]
  constructor
  · exact K.toSubalgebra.sum_mem fun i _ =>
      K.mul_mem (K.toSubalgebra.pow_mem (K.toSubalgebra.intCast_mem d) _)
        (K.mul_mem (hc _ (x i).2) (y i).2)
  · apply IsIntegral.sum
    intro i _
    have hz : IsIntegral ℤ (conj ((d : ℂ) * (x i : ℂ)) * ((d : ℂ) * (y i : ℂ))) :=
      ((h x hx i).map (starRingEnd ℂ).toIntAlgHom).mul (h y hy i)
    rw [map_mul, map_intCast, mul_mul_mul_comm, ← sq] at hz
    exact hz

end CatLib
