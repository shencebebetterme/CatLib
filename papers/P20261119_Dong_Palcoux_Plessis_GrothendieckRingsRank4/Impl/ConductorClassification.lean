/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.ConductorDescent
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.Classification

/-! # From the conductor dichotomy to the Table 1 classification -/
@[expose] public section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization CatLib.FusionCenter
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The finite census after Theorem 3.1. The Galois branch uses the
indicator bound with a Perron conjugate. In the exceptional branch
the exact dimension already lies in the search interval. -/
theorem classification_of_rank_four_conductors (rank : Fintype.card (SimpleClass C) = 4)
    (bounds : RankFourConductorBounds C) : ∃! m : Model, m.Represents C := by
  classical
  let s := simpleDoubleDualIso (C := C) ℂ
  obtain ⟨spherical, alt⟩ := dimension_dichotomy_of_conductors rank bounds s
  apply classification_of_spherical_bounded_rank_four rank spherical
  intro sd
  rcases alt with ⟨σ, he⟩ | ⟨_, _, fp⟩
  · obtain ⟨p, hs⟩ := spherical
    let := fusionCategory_center ℂ C
    let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
    let := Fintype.ofFinite (SimpleClass (Center C))
    rw [intrinsic_eq_spherical s p hs] at he
    exact globalFPDim_lt_3600_of_galois_global sd rank p hs σ he
  · rw [fp]
    have small : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3)]; norm_num
    linarith

/-- The based-ring isomorphism in Theorem 1.1, using the conductor
descent for sphericality and the uniform dimension bound. -/
theorem grothendieck_ring_iso_table_one_of_conductors (rank : Fintype.card (SimpleClass C) = 4)
    (bounds : RankFourConductorBounds C) :
    ∃ (m : Model) (φ : m.table_laws.regularAlgebra ≃+* GrothendieckRing C)
      (e : Fin 4 ≃ SimpleClass C),
      ∀ i, φ (m.table_laws.basis i) = GrothendieckRing.of (e i).rep := by
  obtain ⟨m, ⟨rep⟩, _⟩ := classification_of_rank_four_conductors rank bounds
  exact ⟨m, rep.ringEquiv, rep.indices, rep.on_basis⟩

end Papers.Rank4
