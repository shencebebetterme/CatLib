/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:41:38 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.VacuumNorm
public import CatLib.FusionCategory.Dimension.MoritaIntegrality
public import CatLib.FusionCategory.Sphericalization.PerronConjugate
public import CatLib.TensorCategory.Unitary.PseudoUnitary

/-! # Bad primes from simple dimensions

In a weakly integral fusion category, the squared norms equal the squared
FP dimensions. For a group-theoretical category the dimensions themselves
are integers. A prime dividing one of them rules out a common rigid form.
See Etingof and Gelaki, *Reductions of tensor categories modulo primes*,
Proposition 2.4 and the necessary direction of Theorem 3.5.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

section
variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- In a pseudo-unitary category the intrinsic squared norm of any simple
is `FPdim(X)²`, for every double-dual identification. -/
theorem squaredNorm_eq_fpDim_sq (pu : IsPseudoUnitary C) {X : C} [Simple X]
    (s : X ≅ (doubleDual C).obj X) :
    squaredNormOfIso ℂ s = (fusionFPDim ℂ X : ℂ) ^ 2 := by
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  obtain ⟨p,hs,h⟩ := IntrinsicSphericalization.positive_spherical_of_pseudoUnitary pu
  let i := SimpleClass.of X
  have balanced : Balanced (p.iso.app i.rep) := by
    change p.dim i.rep = leftQuantumTrace (rightAdjointMate (p.iso.inv.app i.rep))
    exact (hs i.rep).trans (congrArg leftQuantumTrace
      (pivotal_dual_component p (Iso.ext (pivotal_unit_component p)) i.rep))
  have e : i.rep ≅ X := SimpleClass.repOfIso X
  rw [← squaredNormOfIso_congr ℂ e (p.iso.app i.rep) s,squaredNorm_of_balanced ℂ balanced,
    ← fusionFPDim_iso ℂ e]
  exact congrArg (· ^ 2) (p.dimension_eq_fpDim_of_positive h i)

end

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C] {p : ℕ}

/-- A good reduction of a weakly integral category forces every integer
`FPdim(X)²` to be prime to the residue characteristic. -/
theorem HasRecouplingReduction.not_dvd_simple_square (red : HasRecouplingReduction ℂ C p)
    (hw : IsWeaklyIntegralFusion (C := C) ℂ) {X : C} [Simple X]
    {n : ℕ} (h : fusionFPDim ℂ X ^ 2 = n) : ¬ p ∣ n := by
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  have pu := IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral hw
  obtain ⟨s,_,_⟩ := IntrinsicSphericalization.positive_spherical_of_pseudoUnitary pu
  apply red.not_dvd_squaredNorm (X := X) (s.iso.app X)
  rw [squaredNorm_eq_fpDim_sq pu,← Complex.ofReal_pow,h,Complex.ofReal_natCast]

/-- Necessary direction of the good-prime test for group-theoretical
fusion categories. The positive integer `n` is computed on the actual simple `X`. -/
theorem IsGroupTheoreticalFusion.goodPrime_simple_dimension (gt : IsGroupTheoreticalFusion ℂ C)
    (red : HasRecouplingReduction ℂ C p) (X : C) [Simple X] :
    ∃ n : ℕ, 0 < n ∧ fusionFPDim ℂ X = n ∧ ¬ p ∣ n := by
  have h := gt.integral
  obtain ⟨z,hz⟩ := h X
  have pos : 0 < fusionFPDim ℂ X := fusionFPDim_pos_of_nonzero ℂ _
    (fun eq => id_nonzero X (eq.eq_of_src _ _))
  have zp : 0 < z := by rw [hz] at pos; exact_mod_cast pos
  have e : fusionFPDim ℂ X = z.toNat := by rw [hz]; exact_mod_cast (Int.toNat_of_nonneg zp.le).symm
  refine ⟨z.toNat,by omega,e,fun dvd => ?_⟩
  exact red.not_dvd_simple_square (h.isWeaklyIntegral ℂ) (X := X) (n := z.toNat ^ 2)
    (by rw [e,Nat.cast_pow]) (dvd_pow dvd (by decide))

end CatLib
