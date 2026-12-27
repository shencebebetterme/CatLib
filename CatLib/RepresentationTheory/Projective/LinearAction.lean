/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:33:00 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.Algebra
public import CatLib.RepresentationTheory.Projective.Action
public import CatLib.TensorCategory.Module.ModuleFunctors
public import CatLib.Models.FiniteVectorSpaces

/-! # The module category of projective representations (EGNO 7.4.9)

The diagonal action is bilinear. On forgetting the projective action its
first variable is ordinary tensoring with a finite-dimensional vector space,
so both adjoints exist and it preserves finite limits and colimits.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveRep

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped CatLib.FiniteVectorSpaces
set_option backward.isDefEq.respectTransparency false
universe u v
variable {k : Type u} {G : Type v} [Field k] [Group G] {L : Subgroup G}
    {ψ : L → L → kˣ} [Finite L]
    (hψ : IsSubgroupAlgebraCochain (fun _ _ _ => 1) L ψ) (h1 : ψ 1 1 = 1)

omit [Finite L] in
include hψ h1 in
/-- Exactness of the orbit functor in the acting representation. -/
theorem actionRight_exact (X : ProjectiveRep ψ) :
    PreservesFiniteLimits (actionRight (FDRep k G) X) ∧
    PreservesFiniteColimits (actionRight (FDRep k G) X) := by
  let := abelian hψ h1
  obtain ⟨_, _⟩ := forget_exact hψ h1
  let U := FGModuleCat.of k X.V
  let := (tensorRightAdjunction (ᘁU) U).isRightAdjoint
  let := (tensorRightAdjunction U Uᘁ).isLeftAdjoint
  let F := Action.forget (FGModuleCat k) G ⋙ tensorRight U ⋙ forget₂ (FGModuleCat k) (ModuleCat k)
  let : PreservesFiniteLimits (actionRight (FDRep k G) X ⋙ forget ψ) :=
    inferInstanceAs (PreservesFiniteLimits F)
  let : PreservesFiniteColimits (actionRight (FDRep k G) X ⋙ forget ψ) :=
    inferInstanceAs (PreservesFiniteColimits F)
  exact ⟨preservesFiniteLimits_of_reflects_of_preserves _ (forget ψ),
    preservesFiniteColimits_of_reflects_of_preserves _ (forget ψ)⟩

/-- Finite-dimensional projective representations of a finite subgroup form
a linear module category over the representations of the ambient group.
No assumption on the characteristic or the order of the ambient group is needed. -/
theorem linearModuleCategory :
    letI := abelian hψ h1
    LinearModuleCategory (FDRep k G) (ProjectiveRep ψ) k := by
  let := abelian hψ h1
  let := finiteAbelian hψ h1
  exact {
    additive_left V := {
      map_add {_ _} {f g} := hom_ext ((tensorLeft V.V.obj).map_add (f := f.hom) (g := g.hom)) }
    linear_left V := { map_smul f r := hom_ext ((tensorLeft V.V.obj).map_smul r f.hom) }
    linear_right X := { map_smul f r := hom_ext ((tensorRight X.V).map_smul r f.hom.hom) }
    leftExact_right X := (actionRight_exact hψ h1 X).1
    rightExact_right X := (actionRight_exact hψ h1 X).2 }

end CatLib.ProjectiveRep
