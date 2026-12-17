/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankTwo.Classification
public import CatLib.Classification.RankTwo.Pivotal.Radford

/-! # Sphericity for both rank-two fusion rules

A one-dimensional nonunit fusion channel has a single sign under fourth
duality. Choosing that sign gives a spherical pivot on every categorification
of the Fibonacci rule. The same construction covers the pointed rule.
-/

@[expose] public section
noncomputable section

namespace CatLib.RankTwo
open CatLib CategoryTheory CategoryTheory.MonoidalCategory

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The presentation coefficient counts copies of the nonunit in its square. -/
theorem Presentation.nonunit_multiplicity (P : Presentation ℂ C) :
    Module.finrank ℂ (P.x.rep ⟶ P.x.rep ⊗ P.x.rep) = P.n := by
  have sq := (P.coordinates (P.x.rep ⊗ P.x.rep)).symm
  rw [GrothendieckRing.of_tensor, ← P.generator, ← map_mul, RingEquiv.symm_apply_apply,
    QuadraticAlgebra.omega_mul_omega_eq_mk] at sq
  have hh : (Module.finrank ℂ (P.x.rep ⟶ P.x.rep ⊗ P.x.rep) : ℤ) = P.n :=
    congrArg QuadraticAlgebra.im sq
  exact_mod_cast hh

/-- Every categorification of either listed ring admits a spherical pivot. -/
theorem Presentation.spherical_of_coefficient_le_one (P : Presentation ℂ C)
    (hr : Fintype.card (SimpleClass C) = 2) (hn : P.n ≤ 1) : AdmitsSphericalStructure C := by
  let s (i : SimpleClass C) := rankTwoLift hr i.rep
  let hδ := rankTwoFourthDual_monoidal hr
  let e := (object_selfDual ℂ hr P.x.rep).some
  obtain ⟨a, ha, hc⟩ := rankTwoLift_positive_cup hr P.x.rep e
  have hu := unitChannelsPositive_of_duality_channel hδ s hr P.x P.ne_unit (rankTwoLift_unit_dimension hr) a ha hc
  apply spherical_of_pure_nonunit_channel hr (rankTwoFourthDual hr) hδ s P.x P.ne_unit hu
  have dim := signed_multiplicities_add (s P.x) ((s P.x).tensor hδ (s P.x))
  rw [P.nonunit_multiplicity] at dim
  dsimp only
  omega

omit [Fintype (SimpleClass C)] in
/-- A based identification with a second normal form preserves its coefficient. -/
theorem Presentation.coefficient_of_generator (P : Presentation ℂ C)
    {x : SimpleClass C} {n : ℕ} (f : K n ≃+* GrothendieckRing C)
    (hx : x ≠ fusionUnitClass ℂ) (hf : f QuadraticAlgebra.omega = GrothendieckRing.of x.rep) :
    P.n = n := by
  obtain rfl := (P.labels x).resolve_left hx
  exact coefficient_eq_of_based_equiv (P.ringEquiv.trans f.symm)
    (by simp [P.generator, ← hf])

/-- For an arbitrary rank-two category, sphericity is equivalent to having
one of the two listed based rings. -/
theorem Presentation.spherical_iff_coefficient_le_one (P : Presentation ℂ C)
    (hr : Fintype.card (SimpleClass C) = 2) : AdmitsSphericalStructure C ↔ P.n ≤ 1 := by
  refine ⟨?_, P.spherical_of_coefficient_le_one hr⟩
  rintro ⟨p, _⟩
  obtain ⟨x, n, f, hn, hx, hf⟩ := classification_of_pivotal hr p
  exact (P.coefficient_of_generator f hx hf) ▸ hn

/-- Sphericity holds without further hypotheses below the first excluded
rank-two Frobenius–Perron dimension. -/
theorem spherical_below_cutoff (hr : Fintype.card (SimpleClass C) = 2)
    (h : fusionGlobalFPDim (C := C) ℂ < 4 + 2 * Real.sqrt 2) : AdmitsSphericalStructure C := by
  obtain ⟨P⟩ := nonempty_presentation ℂ C hr
  obtain ⟨_, _, f, hn, hx, hf⟩ := classification_below_cutoff ℂ hr h
  exact P.spherical_of_coefficient_le_one hr ((P.coefficient_of_generator f hx hf) ▸ hn)

end CatLib.RankTwo
