/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:46:56 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.ConjugateCriterion
public import CatLib.Models.FiniteGroupRepresentations.ModuleGrading
public import CatLib.TensorCategory.Module.LeftActionEquivalence

/-! # Module equivalence determines the conjugacy class (EGNO 7.12.24)

The regular twisted representation is a separator. Its image must
therefore admit a nonzero map to the regular carrier on the other side.
A nonzero homogeneous component identifies the simple function modules
up to a translation. This proves uniqueness without nondegeneracy of the
multipliers or any restriction on the characteristic.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveRep

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits FiniteGroupRepresentations
set_option backward.isDefEq.respectTransparency false

universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] {H K : Subgroup G}
    {ψ : H → H → kˣ} {χ : K → K → kˣ}
    (hψ : IsSubgroupAlgebraCochain (fun _ _ _ => 1) H ψ) (h1 : ψ 1 1 = 1)
    (hχ : IsSubgroupAlgebraCochain (fun _ _ _ => 1) K χ) (h1' : χ 1 1 = 1)

local notation "R" => regular hψ h1
local notation "S" => regular hχ h1'
local notation "A" => Mon.X (functionAlgebra k G)
local notation "T" => TwistedGroupAlgebra hψ h1

/-- Every vector is the value at the unit of a map from the regular carrier. -/
def regularEvaluation (X : ProjectiveRep ψ) (v : X.V) : (R).A ⟶ X where
  hom := ModuleCat.ofHom ((algebraAction hψ h1 X).toLinearMap.flip v)
  comm g a := by
    change algebraAction hψ h1 X (basis hψ h1 g * (show T from a)) v =
      X.ρ g (algebraAction hψ h1 X a v)
    rw [map_mul, algebraAction_basis]
    rfl

/-- The regular twisted representation is a separator for all projective
representations with its prescribed multiplier. -/
theorem regular_isSeparator : IsSeparator (R).A := by
  apply (Preadditive.isSeparator_iff _).mpr
  intro X Y f vanish
  apply hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  have eq := congrArg (fun t => t.hom.hom (1 : T)) (vanish (regularEvaluation hψ h1 X v))
  change f.hom.hom (algebraAction hψ h1 X 1 v) = 0 at eq
  rw [map_one] at eq
  exact eq

include hψ h1 hχ h1' in
/-- An equivalence of the `Rep(G)`-module categories of projective representations
identifies the subgroups up to conjugacy and their cocycles up to coboundary. -/
theorem conjugate_of_equivalence
    (E : ModuleEquivalence (FDRep k G) (ProjectiveRep ψ) (ProjectiveRep χ)) :
    Conjugate ψ χ := by
  let := abelian hψ h1
  let := abelian hχ h1'
  let := linearModuleCategory hψ h1
  let := linearModuleCategory hχ h1'
  let := regular_simple hψ h1
  let := regular_simple hχ h1'
  let F := LeftActionModules.mapEquivalence (A) E
  let P := F.functor.obj (R)
  let : Simple P := simple_obj F.functor (R)
  have sep : IsSeparator P.A :=
    (regular_isSeparator hψ h1).leftAdjoint_obj E.toFunctor.asEquivalence.toAdjunction
  obtain ⟨f, nf⟩ : ∃ f : P.A ⟶ (S).A, f ≠ 0 := by
    by_contra! h
    apply LeftActionModules.carrier_nonzero (S)
    rw [IsZero.iff_id_eq_zero]
    exact (Preadditive.isSeparator_iff P.A).mp sep _ (fun f => by rw [Category.comp_id, h f])
  obtain ⟨x, ⟨i⟩⟩ := ModuleFrame.exists_translation_iso P (S) f nf
  exact conjugate_of_translation_iso hψ h1 hχ h1' E x i

end CatLib.ProjectiveRep
