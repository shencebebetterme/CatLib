/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:59:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ScalarDivisibility
public import CatLib.FusionCategory.Pointed.CategoricalDimension

/-! # A local norm criterion for Frobenius divisibility

It suffices to compare a noninvertible simple with the noninvertible
constituents of its product with its dual. In particular, a common
intrinsic squared norm for all noninvertible simples suffices.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter IntrinsicSphericalization BalancedCover
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
local notation "I" => SimpleClass C

namespace Tower
variable [Fintype (SimpleClass C)]
local notation "B" => fusionBasedRingData (C := C) ℂ

theorem Branch.nonsimple {x a : I} (h : Branch C x a) : ¬ Simple (a.rep ⊗ x.rep) := by
  intro sm
  have unique (j : I) (e : (B).Occurs a x j) :
      j = SimpleClass.of (a.rep ⊗ x.rep) := by
    obtain ⟨f,hf⟩ := (fusion_coeff_ne_zero_iff ℂ a x j).mp e
    let := isIso_of_hom_simple hf
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨asIso f⟩
  obtain ⟨nz,j,ne,occ⟩ := h
  exact ne ((unique j occ).trans (unique x
    ((signed_weights C).support a x x (by exact_mod_cast nz))).symm)

theorem Branch.noninvertible {x a : I} (h : Branch C x a) :
    ¬ IsTensorInvertible x.rep ∧ ¬ IsTensorInvertible a.rep := by
  constructor
  · intro inv
    let := inv.isEquivalence_tensorRight
    exact h.nonsimple (simple_obj (tensorRight x.rep) a.rep)
  · intro inv
    let := inv.isEquivalence_tensorLeft
    exact h.nonsimple (simple_obj (tensorLeft a.rep) x.rep)

theorem Branch.constituent {x a : I} (h : Branch C x a) :
    ∃ f : a.rep ⟶ x.rep ⊗ x.repᘁ, f ≠ 0 := by
  apply (fusion_coeff_dual_ne_zero_iff ℂ x a).mp
  apply (signed_weights C).support x (fusionDualClass ℂ x) a
  rw [signed_square]
  exact_mod_cast h.1

end Tower

open Tower

theorem divisibility_of_branch_norms
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (test : ∀ x a : I, ¬ IsTensorInvertible x.rep → ¬ IsTensorInvertible a.rep →
      (∃ f : a.rep ⟶ x.rep ⊗ x.repᘁ, f ≠ 0) →
      IsIntegral ℤ (squaredNormOfIso ℂ (s a) / squaredNormOfIso ℂ (s x))) :
    Divisibility C := by
  let := SimpleClass.fintype ℂ C
  intro t X _ u
  let x := SimpleClass.of X
  rw [categoricalDimOfIso_independent ℂ t s,← squaredNormOfIso_congr ℂ (SimpleClass.repOfIso X) (s x) u]
  apply global_of_branches s x
  intro a h
  have r := test x a h.noninvertible.1 h.noninvertible.2 h.constituent
  rw [norm_eq C s,norm_eq C s,← div_pow] at r
  exact (isIntegral_intCast _).mul (IsIntegral.of_pow (by decide : 0 < 2) r)

theorem divisibility_of_common_noninvertible_norm
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (same : ∀ x a : I, ¬ IsTensorInvertible x.rep → ¬ IsTensorInvertible a.rep →
      squaredNormOfIso ℂ (s a) = squaredNormOfIso ℂ (s x)) :
    Divisibility C := by
  apply divisibility_of_branch_norms s
  intro x a hx ha _
  obtain ⟨r,hr,e⟩ := squaredNormOfIso_positive s x
  rw [same x a hx ha,e,div_self (Complex.ofReal_ne_zero.mpr hr.ne')]
  exact isIntegral_one

end CatLib.Frobenius
