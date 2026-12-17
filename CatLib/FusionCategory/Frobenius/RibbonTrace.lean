/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:33:37 +08:00
-/
module

public import CatLib.FusionCategory.Center.MultiplicityTrace
public import CatLib.NumberTheory.BoundedPowerSums
public import CatLib.TensorCategory.Pivotal.PivotalIntegrality
public import CatLib.TensorCategory.Ribbon.SMatrix
import CatLib.TensorCategory.Semisimple.FusionConstructors

/-! # Ribbon traces from the spectra of multiplicity actions

The opening of Lemma 5.2 of Hexagon 2612.01644v2 passes from integral
braid eigenvalues to integral closures of colored braids. The results here
apply to any endomorphism satisfying the corresponding spectral or local
trace bounds on each simple multiplicity space.
-/

public section
namespace CatLib.Frobenius
open CategoryTheory FusionCenter

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] {X : C}

omit [IsAlgClosed k] in
/-- Postcomposition by `a^n` is the `n`th power of the multiplicity action. -/
theorem rightComp_pow (Y : C) (a : End X) (n : ℕ) :
    Linear.rightComp k Y (a ^ n).asHom = Linear.rightComp k Y a.asHom ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact LinearMap.ext fun f ↦ Category.comp_id f
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]
    exact LinearMap.ext fun f ↦ (Category.assoc f a.asHom (a ^ n).asHom).symm

variable [BraidedCategory C] (r : RibbonStructure C) (a : End X)

/-- Expanding the `n`th ribbon trace in ordinary traces uses the pivotal
dimensions attached to the ribbon structure. -/
theorem ribbonTrace_pow_eq_sum [Fintype (SimpleClass C)] (n : ℕ) :
    ribbonTrace k r X (a ^ n).asHom = ∑ i : SimpleClass C,
      pivotalDimension k r.toBraidingTwist.toPivotal i.rep *
        LinearMap.trace k _ (Linear.rightComp k i.rep a.asHom ^ n) := by
  rw [ribbonTrace_eq_sum_multiplicity_trace]
  simp only [ribbonTrace_id_eq_pivotalDimension, rightComp_pow]

/-- Integral eigenvalues on the multiplicity spaces imply integral ribbon
traces of every power, including the original closure at `n = 1`. -/
theorem ribbonTrace_pow_isIntegral_of_integral_eigenvalues
    (h : ∀ (i : SimpleClass C) (x : k),
      Module.End.HasEigenvalue (Linear.rightComp k i.rep a.asHom) x → IsIntegral ℤ x)
    (n : ℕ) : IsIntegral ℤ (ribbonTrace k r X (a ^ n).asHom) := by
  let := SimpleClass.fintype k C
  rw [ribbonTrace_pow_eq_sum]
  exact IsIntegral.sum _ fun i _ ↦ (pivotalDimension_isIntegral k _ _).mul
    (trace_pow_isIntegral_of_integral_eigenvalues _ (h i) n)

/-- Local version. Separate bounds for the ordinary traces of powers on
each multiplicity space imply that the ribbon trace has absolute value at
most one. The bound can vary with the simple label. -/
theorem ribbonTrace_pow_le_one_of_bounded_traces [CharZero k]
    (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)
    (h : ∀ i : SimpleClass C, ∃ B : ℝ, ∀ n : ℕ, 0 < n →
      v (LinearMap.trace k _ (Linear.rightComp k i.rep a.asHom ^ n)) ≤ B)
    (n : ℕ) : v (ribbonTrace k r X (a ^ n).asHom) ≤ 1 := by
  let := SimpleClass.fintype k C
  rw [ribbonTrace_pow_eq_sum]
  apply abv_sum_le_one v hv
  intro i _
  rw [map_mul]
  exact (mul_le_of_le_one_right (v.nonneg _)
    (trace_pow_le_one_of_bounded_traces v _ hv (h i) n)).trans
    (abv_le_one_of_isIntegral v hv (pivotalDimension_isIntegral k _ _))

end CatLib.Frobenius
