/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:39:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RibbonTrace
public import CatLib.NumberTheory.IntegralPowerSums
public import CatLib.TensorCategory.Ribbon.BraidClosure

/-! # Monochromatic braid spectra on multiplicity spaces

For the Artin group acting on `X^⊗n`, integral character values are
equivalent to integral spectra. Inverting the braid gives algebraic units.
This concerns one repeated color, with arbitrary object `X`. The result
does not construct the simultaneous lattices for color-preserving subgroups
in Corollary 4.4 of Hexagon 2612.01644v2.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory ArtinBraid FusionCenter

variable (k : Type*) [Field k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C]

/-- The action on `Hom(S, X^⊗n)` by postcomposition with the actual
braid automorphism. The tensor power starts with the tensor unit. -/
def braidMultiplicityAction (X S : C) (n : ℕ) :
    GroupOn n →* Module.End k (S ⟶ InvolutiveCrossing.power (tensorRight X) (𝟙_ C) n) where
  toFun b := Linear.rightComp k S (action X (𝟙_ C) n b).asIso.hom
  map_one' := by
    rw [map_one]
    exact LinearMap.ext fun f ↦ Category.comp_id f
  map_mul' a b := by
    rw [map_mul]
    exact LinearMap.ext fun f ↦ (Category.assoc f _ _).symm

variable (C) in
/-- Every eigenvalue on every simple multiplicity space of a one-color
tensor power is an algebraic integer. -/
def MonochromaticBraidSpectrum : Prop :=
  ∀ (X S : C) [Simple S] (n : ℕ) (b : GroupOn n) (x : k),
    (braidMultiplicityAction k X S n b).HasEigenvalue x → IsIntegral ℤ x

variable (C) in
/-- The ordinary characters of the same representations take values in
the algebraic integers. -/
def MonochromaticBraidCharacters : Prop :=
  ∀ (X S : C) [Simple S] (n : ℕ) (b : GroupOn n),
    IsIntegral ℤ (LinearMap.trace k _ (braidMultiplicityAction k X S n b))

variable [IsAlgClosed k] [CharZero k]

/-- It suffices to control the ordinary character of each positive power of
the given braid. No field of definition or semisimplicity of the action is used. -/
theorem braid_eigenvalue_isIntegral_of_power_traces (X S : C) {n : ℕ} (b : GroupOn n)
    (h : ∀ m : ℕ, 0 < m →
      IsIntegral ℤ (LinearMap.trace k _ (braidMultiplicityAction k X S n (b ^ m))))
    {x : k} (hx : (braidMultiplicityAction k X S n b).HasEigenvalue x) :
    IsIntegral ℤ x :=
  isIntegral_eigenvalue_of_integral_traces _ (by simpa only [map_pow] using h) hx

/-- Integral character values detect integral spectrum, since the group
contains all powers of each element. -/
theorem monochromaticBraidSpectrum_iff_characters :
    MonochromaticBraidSpectrum k C ↔ MonochromaticBraidCharacters k C := by
  constructor
  · intro h X S _ n b
    simpa only [pow_one] using
      trace_pow_isIntegral_of_integral_eigenvalues _ (h X S n b) 1
  · intro h X S _ n b x hx
    exact braid_eigenvalue_isIntegral_of_power_traces k X S b (fun m _ ↦ h X S n (b ^ m)) hx

omit [CharZero k] [IsAlgClosed k] in
/-- The inverse braid acts with reciprocal eigenvalue on the same line,
so integral spectra give units in the ring of algebraic integers. -/
theorem braid_eigenvalue_isUnit (h : MonochromaticBraidSpectrum k C)
    (X S : C) [Simple S] {n : ℕ} (b : GroupOn n) {x : k}
    (hx : (braidMultiplicityAction k X S n b).HasEigenvalue x) :
    IsUnit (⟨x, h X S n b x hx⟩ : integralClosure ℤ k) := by
  let ρ := braidMultiplicityAction k X S n
  obtain ⟨u, hu, hne⟩ := hx.exists_hasEigenvector
  have he : ρ b u = x • u := Module.End.mem_eigenspace_iff.mp hu
  have hi : x • ρ b⁻¹ u = u := by
    rw [← map_smul, ← he, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
      map_one, Module.End.one_apply]
  have hn : x ≠ 0 := fun hz ↦ hne (hi.symm.trans (by rw [hz, zero_smul]))
  have hinv : (ρ b⁻¹).HasEigenvalue x⁻¹ := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := u)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hne⟩
    exact (inv_smul_smul₀ hn _).symm.trans (congrArg (x⁻¹ • ·) hi)
  exact isUnit_iff_exists_inv.mpr ⟨⟨x⁻¹, h X S n b⁻¹ _ hinv⟩, Subtype.ext (mul_inv_cancel₀ hn)⟩

omit [CharZero k] in
/-- The scalar of a closed one-color braid is integral once its
multiplicity spectra are integral. -/
theorem braid_closure_isIntegral (h : MonochromaticBraidSpectrum k C)
    (r : RibbonStructure C) (X : C) {n : ℕ} (b : GroupOn n) :
    IsIntegral ℤ ((TensorCategory.unitEndEquiv (k := k) (C := C)).symm (closure r X b)) := by
  have hi := ribbonTrace_pow_isIntegral_of_integral_eigenvalues k r
    (Aut.toEnd (action X (𝟙_ C) n b)) (fun i ↦ h X i.rep n b) 1
  rw [pow_one] at hi
  exact hi

end CatLib.Frobenius
