/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:33:44 +08:00
-/
import CatLib.RepresentationTheory.Projective.LinearAction

/-! EGNO 7.4.9 and the target of 7.12.20. -/

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits CatLib
open scoped TensorProduct MonoidalLeftAction

universe u v
variable {k : Type u} {G : Type v} [Field k] [Group G]
    {L : Subgroup G} {ψ : L → L → kˣ}

example (V : FDRep k G) (X : ProjectiveRep ψ) (g : L) (v : V) (x : X.V) :
    (V ⊙ₗ X).ρ g (v ⊗ₜ[k] x) = V.ρ g.val v ⊗ₜ[k] X.ρ g x :=
  ProjectiveRep.action_ρ_apply_tmul V X g v x

variable [Finite L] (hψ : IsSubgroupAlgebraCochain (fun _ _ _ => 1) L ψ)
    (h1 : ψ 1 1 = 1)

example :
    letI := ProjectiveRep.abelian hψ h1
    FiniteAbelianCategory k (ProjectiveRep ψ) ∧
      LinearModuleCategory (FDRep k G) (ProjectiveRep ψ) k :=
  ⟨ProjectiveRep.finiteAbelian hψ h1, ProjectiveRep.linearModuleCategory hψ h1⟩

#check ProjectiveRep.ρ_mul_apply
#check ProjectiveRep.ρEquiv
#check ProjectiveRep.isoMk
#check ProjectiveRep.actionOfHom
#check ProjectiveRep.subgroupAction
#check ProjectiveRep.action_ρ_apply_tmul
#check ProjectiveRep.actionHom_apply_tmul
#check ProjectiveRep.actionAssocIso_apply_tmul
#check ProjectiveRep.actionUnitIso_apply_tmul
#check ProjectiveRep.basis_mul
#check ProjectiveRep.algebraEquivalence
#check ProjectiveRep.abelian
#check ProjectiveRep.finiteAbelian
#check ProjectiveRep.forget_exact
#check ProjectiveRep.linearModuleCategory
#print axioms ProjectiveRep.ρ_bijective
#print axioms ProjectiveRep.toProjectiveRightAction
#print axioms ProjectiveRep.actionOfHom
#print axioms ProjectiveRep.subgroupAction
#print axioms ProjectiveRep.action_ρ_apply_tmul
#print axioms ProjectiveRep.actionHom_apply_tmul
#print axioms ProjectiveRep.actionAssocIso_apply_tmul
#print axioms ProjectiveRep.actionUnitIso_apply_tmul
#print axioms ProjectiveRep.basis_mul
#print axioms ProjectiveRep.algebraEquivalence
#print axioms ProjectiveRep.abelian
#print axioms ProjectiveRep.finiteAbelian
#print axioms ProjectiveRep.forget_exact
#print axioms ProjectiveRep.actionRight_exact
#print axioms ProjectiveRep.linearModuleCategory
