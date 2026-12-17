/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:51:52 +08:00
-/
module

public import papers.P20261216_Shen_PivotalHeight.Impl.PointedSpecialization
public import papers.P20261216_Shen_PivotalHeight.Impl.DirectGluing
public import CatLib.Models.WZW.ExceptionalFour.Adjoint
public import CatLib.FusionCategory.ModularHeight.CyclicCharge

/-! # The rank-48 equality case for a proper extension of G₂ at level four -/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight
open CategoryTheory MonoidalCategory Limits ModularHeight
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open WZW.ExceptionalFour FusionCenter BalancedCover
set_option maxRecDepth 3600
set_option synthInstance.maxHeartbeats 160000

/-- Specialize Proposition 10.5 to the algebra of Lin–Zheng, Lemma 4.1.
The only input is a nontrivial connected étale algebra in the given WZW
category. Its norm, the equivalence of local modules, absence of pivots,
rank, triviality of both grading groups and universality all follow. -/
theorem lin_zheng (A : S) [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    (proper : ¬ Nonempty (A ≅ 𝟙_ S)) :
    ∃ C : Model, C.rank = 48 ∧ C.height = ⊤ ∧ Subsingleton C.group ∧
      Subsingleton C.marked ∧ UniversalRank 48 := by
  let := SimpleClass.fintype ℂ S
  obtain ⟨eq,half⟩ := nontrivial_data A h proper
  let := h.1.1
  let := LocalModules.braidedFusion ℂ A h
  let := (LocalModules.braidedFusion ℂ A h).rigid
  let := SimpleClass.fintype ℂ (LocalModules A)
  have dim : fusionGlobalFPDim (C := (ambient.condense A h).C) ℂ = 4 := by
    change fusionGlobalFPDim (C := LocalModules A) ℂ = _
    rw [LocalModules.globalFPDim ℂ A h ambient.nd, half, mul_pow, mul_div_cancel_right₀]
    · norm_num
    · exact pow_ne_zero _ (LocalModules.fpDim_pos_of_connectedEtale ℂ h).ne'
  obtain ⟨E⟩ := cyclic_of_charge (X := ambient.condense A h)
    (LocalModules.positiveRibbon A h S_positive)
    ((Witt.charge_local (X := ambient) A h S_positive).trans S_charge) dim
  obtain ⟨u,B,res⟩ := pointed_bounds (M := ambient) A h S_positive E
  obtain ⟨top,rank⟩ := res.2.2.2.2 WZW.ExceptionalFour.trivial eq
  have triv (V : S) (t : IsTensorInvertible V) : Nonempty (V ≅ 𝟙_ S) :=
    toSkeleton_eq_toSkeleton_iff.mp (congrArg Units.val
      (WZW.ExceptionalFour.trivial ((isTensorInvertible_iff_isUnit _).mp t).unit))
  let group := B.group_trivial triv (by omega)
  have np := (pivotalHeight_eq_top_iff _).mp top
  have hz : signDegree B.boundary.C ∈ commutator (markedGroup B.boundary.C) := by
    by_contra bad
    exact np ((pivotal_iff_signDegree _).mpr bad)
  exact ⟨B.boundary,rank,top,group,markedGroup_subsingleton B.boundary.C hz,
    (theorem_5_7_rank _).mpr ⟨B.boundary,rank,top,group⟩⟩

/-- Proposition 10.5, equality at infinite height. Both symplectic factors
and the proper extension at level four in G₂ are constructed in CatLib. -/
theorem proposition_10_5_equality :
    ∃ C : Model, C.rank = 48 ∧ C.height = ⊤ ∧ Subsingleton C.group ∧
      Subsingleton C.marked ∧ UniversalRank 48 := by
  obtain ⟨A,m,h,proper⟩ := WZW.ExceptionalFour.exists_proper
  exact lin_zheng A h proper

/-- Corollary 1.1, realization of each marked group at rank 48 times its order. -/
theorem corollary_1_1 : UniversalRank 48 := by
  obtain ⟨_,_,_,_,_,u⟩ := proposition_10_5_equality
  exact u

end CatLib.PivotalHeight
