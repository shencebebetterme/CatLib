/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:09:22 +08:00
-/
module

public import CatLib.GroupTheory.Fitting
public import CatLib.Models.FiniteGroupRepresentations.Nilpotence
public import CatLib.FusionCategory.Grading.AdjointBounds
public import CatLib.FusionCategory.Pointed.NeutralEquivalence

/-! # Gelaki–Naidu, Corollary 4.3. Nilpotence and the two class bounds -/

@[expose] public section
noncomputable section
namespace CatLib.GroupTheoreticalCategory
open CategoryTheory MonoidalCategory Limits GradedVec.SubgroupAlgebra MonObj
open DoubleCosetSupport MonoidalLeftAction
open scoped FiniteGroupRepresentations Classical MonoidalLeftAction
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {hω : IsAssociatorCocycle ω} {H : Subgroup G} {ψ : H → H → kˣ}
  {hψ : IsSubgroupAlgebraCochain ω H ψ}
variable [IsAlgClosed k] [CharZero k]
local notation "D" => GroupTheoreticalCategory hω H ψ hψ
local notation "N" => neutralClasses (hω := hω) (hψ := hψ)

attribute [local instance] subgroupOrder ClosedSimpleClasses.fusionCategory

/-- Every stage at which the bimodule series terminates also kills H. -/
theorem central_lower {n : ℕ}
    (h : ∀ X : D, tensorUpperCentral n X ↔ IsSumOfTensorUnits X) :
    Subgroup.upperCentralSeries H n = ⊤ := by
  let := SimpleClass.fintype k D
  obtain ⟨e,⟨_⟩,_⟩ := neutral_equivalence (hω := hω) (hψ := hψ)
  exact (FiniteGroupRepresentations.upper_eq_units_iff k H n).mp
    (upperCentral_of_equivalence k e ((N).upperCentral_bound h))

/-- Adding the defect of H to the class of H suffices. Both inputs can
be upper bounds instead of the least possible lengths. -/
theorem central_upper {d n : ℕ} (defect : normalSeries H d = H)
    (classBound : Subgroup.upperCentralSeries H n = ⊤) :
    ∀ X : D, tensorUpperCentral (d+n) X ↔ IsSumOfTensorUnits X := by
  let := SimpleClass.fintype k D
  obtain ⟨e,⟨_⟩,_⟩ := neutral_equivalence (hω := hω) (hψ := hψ)
  let : e.symm.functor.Monoidal := e.inverseMonoidal
  let : e.symm.functor.Linear k := inferInstanceAs (e.inverse.Linear k)
  have t := upperCentral_of_equivalence k e.symm
    ((FiniteGroupRepresentations.upper_eq_units_iff k H n).mpr classBound)
  exact DoubleCosetGrading.fusion_upper_bound (grading := grading (hω := hω) (hψ := hψ))
    defect ((N).adjoint_bound t)

theorem nilpotent_iff_subnormal_nilpotent :
    IsNilpotentFusion D ↔ H.IsSubnormal ∧ Group.IsNilpotent H := by
  let := SimpleClass.fintype k D
  constructor
  · intro h
    have sub := ((GroupTheoreticalCategory.nilpotent_iff (hω := hω) (hψ := hψ)).mp h).1
    obtain ⟨n,w⟩ := h
    exact ⟨sub,
      ⟨n,central_lower (hω := hω) (hψ := hψ) w⟩⟩
  · rintro ⟨sub,⟨n,w⟩⟩
    obtain ⟨d,t⟩ := (DoubleCosetSupport.nilpotent_iff_subnormal H).mpr sub
    exact ⟨d+n,central_upper ((trivial_iff H d).mp t) w⟩

/-- Nilpotence depends only on H inside G, independently of ω and ψ. -/
theorem nilpotent_iff_normalClosure :
    IsNilpotentFusion D ↔ Group.IsNilpotent (Subgroup.normalClosure (H : Set G)) :=
  nilpotent_iff_subnormal_nilpotent.trans (Fitting.normalClosure_iff H).symm

end CatLib.GroupTheoreticalCategory
