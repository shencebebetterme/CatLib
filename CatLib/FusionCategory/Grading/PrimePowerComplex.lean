/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:22:49 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PrimePower
public import CatLib.FusionCategory.Sphericalization.PositivePivot

/-! # Prime and prime-power dimensions over the complex numbers

Weak integrality gives the positive spherical structure needed for the
class equation. No pivotal or grading data are assumed in these
specializations of EGNO 9.14.1 and 9.14.5.
-/

@[expose] public section
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- A complex fusion category of dimension pⁿ, n positive, admits a
faithful grading by the cyclic group of order p. -/
theorem exists_prime_grading {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (dim : fusionGlobalFPDim (C := C) ℂ = ((p^n : ℕ) : ℝ)) :
    ∃ q : FusionGrading ℂ C (Multiplicative (ZMod p)), Function.Surjective q.degree := by
  have weak : IsWeaklyIntegralFusion (C := C) ℂ := ⟨(p^n : ℕ), by exact_mod_cast dim⟩
  obtain ⟨s,⟨hs,agreement⟩,_⟩ := weak.existsUnique_positivePivot
  exact exists_prime_grading_of_spherical ℂ C hp hn dim s hs fun i d hd => by
    rw [agreement i,hd]
    norm_cast

theorem pointed_of_prime_globalFPDim {p : ℕ} (hp : p.Prime)
    (dim : fusionGlobalFPDim (C := C) ℂ = (p : ℝ)) : IsPointedTensorCategory (C := C) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨q,hq⟩ := exists_prime_grading (C := C) hp (n := 1) one_ne_zero (by simpa using dim)
  exact (bijective_and_pointed ℂ q hq (by simpa using dim)).2

end CatLib.FusionGrading

namespace CatLib.PointedFusionCategory
open CategoryTheory
variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C]

/-- EGNO 9.14.5 over ℂ, identifying the group as C_p. -/
theorem primePresentation {p : ℕ} (hp : p.Prime) (dim : fusionGlobalFPDim (C := C) ℂ = (p : ℝ)) :
    ∃ (ω : Multiplicative (ZMod p) → Multiplicative (ZMod p) → Multiplicative (ZMod p) → ℂˣ)
      (hω : IsAssociatorCocycle ω) (E : TwistedGradedVec ω hω ≌ C),
      E.functor.Linear ℂ ∧ Nonempty E.functor.Monoidal := by
  let : Fact p.Prime := ⟨hp⟩
  let := FiniteAbelianCategory.finite_simples (C := C) (k := ℂ)
  let := Fintype.ofFinite (SimpleClass C)
  obtain ⟨q,hq⟩ := FusionGrading.exists_prime_grading (C := C) hp (n := 1) one_ne_zero (by simpa using dim)
  obtain ⟨ω,hω,E,lin,mon,_⟩ := FusionGrading.exists_twistedEquivalence ℂ q hq (by simpa using dim)
  exact ⟨ω,hω,E,lin,mon⟩

end CatLib.PointedFusionCategory

