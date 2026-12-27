/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:55:45 +08:00
-/
module

public import CatLib.FusionCategory.Braid.SmallNeutral
public import CatLib.Models.WZW.Metaplectic.TypeBSpectrum
public import CatLib.Models.WZW.Metaplectic.TypeDSpectrum

/-! # Finite braid images throughout the orthogonal level-two series

The phase of an integral level-one corner defines a grading of the
fusion category. Consequently every adjoint simple has trivial phase.
The orthogonal chain gives dimensions one and two on this sector, with
no square condition on the remaining spin dimensions.

The type B result develops quantum-topology 4934c65, R1096,
copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory MonoidalCategory DynkinType ArtinBraid
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

variable {t : DynkinType} {k : ℕ} {a : Weight t 1}
local notation "M" => quantumModel t k

namespace Corner
variable [Fintype (SimpleClass (W t k))]

/-- The central phase selection rule viewed as a grading of the category. -/
def grading (h : Integral a) : FusionGrading ℂ (W t k) ℂˣ where
  degree i := Units.mk0 (value a ((M).labels.symm i)) (value_ne _ _)
  mul_degree i j l occ := by
    obtain ⟨x,rfl⟩ := (M).labels.surjective i
    obtain ⟨y,rfl⟩ := (M).labels.surjective j
    obtain ⟨z,rfl⟩ := (M).labels.surjective l
    apply Units.ext
    simp only [Units.val_mul, Units.val_mk0, Equiv.symm_apply_apply]
    apply selection h
    let e := Linear.homCongr ℂ ((M).repIso z) (((M).repIso x) ⊗ᵢ ((M).repIso y))
    unfold mult
    rw [← e.finrank_eq]
    exact Nat.ne_of_gt (Module.finrank_pos_iff_exists_ne_zero.mpr
      ((fusion_coeff_ne_zero_iff ℂ _ _ _).mp occ))

theorem value_of_adjoint (h : Integral a) (x : Weight t k)
    (hx : (fusionUniversalGrading ℂ (W t k)).degree ((M).labels x) = 1) :
    value a x = 1 := by
  obtain ⟨f,hf,_⟩ := fusionUniversalGrading_lift ℂ (W t k) (grading h)
  have eq : (grading h).degree ((M).labels x) = 1 := by rw [← hf,hx,map_one]
  simpa [grading] using congrArg Units.val eq

end Corner

namespace Metaplectic.Spectrum
open Corner
variable {v : Weight t k} {γ : ℕ → Weight t k} {m b : ℕ} {p : Chain v γ m}

theorem weak (s : Spectrum p b) (g : VectorSector v a) (f : value a v = 1)
    (charge : t.charge k v = v) (unit : Weight.vacuum t k ∈ p.block 0) :
    IsWeaklyGroupTheoreticalFusion ℂ (W t k) := by
  let := SimpleClass.fintype ℂ (W t k)
  apply DegreeTwo.weak_of_small_neutral _ (fusionUniversalGrading_faithful ℂ (W t k))
  intro i hi
  obtain ⟨x,rfl⟩ := (M).labels.surjective i
  rw [quantumModel_fpDim]
  obtain ⟨j,rfl⟩ := (s.parity g f charge unit x).mp (value_of_adjoint g.integral x hi)
  cases j with
  | inl j => exact Or.inl (s.dim j)
  | inr j => exact Or.inr (p.dimension (j.val+1) (by omega) (by omega))

end Metaplectic.Spectrum

namespace TypeB.LevelTwo
variable {n : ℕ} (hn : 2 ≤ n)

theorem weak : IsWeaklyGroupTheoreticalFusion ℂ (W (B n hn) 2) :=
  (spectrum hn).weak (vector_sector hn _) (phase_self hn _) (vector_charge hn _)
    (by simp [left_block])

/-- Finite braid images for every object of SO(2n+1)₂. -/
theorem propertyF : PropertyF (W (B n hn) 2) := (weak hn).propertyF

end TypeB.LevelTwo

namespace TypeD.LevelTwo
variable {n : ℕ} (hn : 4 ≤ n)

theorem weak : IsWeaklyGroupTheoreticalFusion ℂ (W (D n hn) 2) :=
  (spectrum hn).weak (vector_sector hn _) (phase_self hn _) (vector_charge hn _)
    (by simp [left_block])

/-- Finite braid images for every object of SO(2n)₂. -/
theorem propertyF : PropertyF (W (D n hn) 2) := (weak hn).propertyF

end TypeD.LevelTwo
end CatLib.WZW
