/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:40:44 +08:00
-/
import CatLib.RepresentationTheory.Projective.Regular

/-! Simplicity, weights and multiplier of the regular object for EGNO 7.12.24. -/

open CategoryTheory CatLib CatLib.ProjectiveRep CatLib.FiniteGroupRepresentations
open scoped TensorProduct
universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] {L : Subgroup G}
    {ψ : L → L → kˣ} (hψ : IsSubgroupAlgebraCochain (fun _ _ _ => 1) L ψ) (h1 : ψ 1 1 = 1)

local notation "R" => ProjectiveRep.regular hψ h1
local notation "t" => regularBasis hψ h1

example (φ : G → k) (x : L) :
    (R).a.hom.hom (φ ⊗ₜ[k] basis hψ h1 x) = φ x.val • basis hψ h1 x :=
  regular_action_basis hψ h1 φ x

example :
    letI := ProjectiveRep.abelian hψ h1
    letI := ProjectiveRep.linearModuleCategory hψ h1
    Simple (R) ∧ (∀ g : L, t g ∈ ModuleFrame.degree (R) g.val) ∧
    t 1 = 𝟙 (R).A ∧ ∀ g h, t g ≫ t h = (ψ g h : k) • t (g * h) := by
  let := ProjectiveRep.abelian hψ h1
  let := ProjectiveRep.linearModuleCategory hψ h1
  exact ⟨regular_simple hψ h1, regularBasis_mem hψ h1, regularBasis_one hψ h1,
    regularBasis_mul hψ h1⟩

#print axioms CatLib.ProjectiveRep.regular
#print axioms CatLib.ProjectiveRep.regular_action_basis
#print axioms CatLib.ProjectiveRep.regular_simple
#print axioms CatLib.ProjectiveRep.regularRightEquiv
#print axioms CatLib.ProjectiveRep.regularBasis
#print axioms CatLib.ProjectiveRep.regularBasis_one
#print axioms CatLib.ProjectiveRep.regularBasis_mul
#print axioms CatLib.ProjectiveRep.regularBasis_mem
