/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:24:35 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.Dimension
public import CatLib.CategoryTheory.Abelian.ProjectiveGeneratorCriterion
public import CatLib.CategoryTheory.Abelian.FiniteLength

/-! # Finite tensor structure on finite group representations in all characteristics

Evaluation at the delta function of the identity identifies maps out
of the regular representation with vectors. This gives a projective
separator without a division by the group order.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations

open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe u
variable (k G : Type u) [Field k] [Group G] [Finite G]

/-- Evaluation at the identity intertwines postcomposition and the underlying linear map. -/
theorem functionsHomEquiv_comp {X Y : FDRep k G} (f : functions k G ⟶ X) (p : X ⟶ Y) :
    functionsHomEquiv k G Y (f ≫ p) = p.hom.hom.hom (functionsHomEquiv k G X f) := rfl

/-- The regular representation is projective, even in modular characteristic. -/
theorem projective_functions : Projective (functions k G) where
  factors {X Y} f p hp := by
    let F := Action.forget (FGModuleCat k) G ⋙ forget₂ (FGModuleCat k) (ModuleCat k)
    have surj : Function.Surjective p.hom.hom.hom :=
      (ModuleCat.epi_iff_surjective (F.map p)).mp (F.map_epi p)
    obtain ⟨x, hx⟩ := surj (functionsHomEquiv k G Y f)
    refine ⟨(functionsHomEquiv k G X).symm x, (functionsHomEquiv k G Y).injective ?_⟩
    rw [functionsHomEquiv_comp, LinearEquiv.apply_symm_apply, hx]

/-- Maps from the regular representation distinguish all equivariant maps. -/
theorem isSeparator_functions : IsSeparator (functions k G) := by
  apply (Preadditive.isSeparator_iff _).2
  intro X Y f h
  apply Action.hom_ext
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  ext x
  obtain ⟨g, rfl⟩ := (functionsHomEquiv k G X).surjective x
  change f.hom.hom.hom _ = 0
  rw [← functionsHomEquiv_comp, h g, map_zero]

/-- The underlying abelian category of representations is finite in arbitrary characteristic. -/
theorem finiteAbelianCategory : FiniteAbelianCategory k (FDRep k G) := by
  let : LocallyFinite k (FDRep k G) := {
    hom_finite := fun _ _ => inferInstance
    finite_length := HasFiniteLength.of_faithful_exact k (Action.forget (FGModuleCat k) G) }
  let := projective_functions k G
  exact FiniteAbelianCategory.ofProjectiveSeparator k _ (isSeparator_functions k G)

/-- The finite tensor structure of `Repₖ(G)` for a finite group over an arbitrary field. -/
@[instance_reducible] def finiteTensorCategory : FiniteTensorCategory k (FDRep k G) := by
  let := finiteAbelianCategory k G
  let : RigidCategory (FDRep k G) := rigid k G
  let : IsMultitensorCategory k (FDRep k G) := {}
  let : IsTensorCategory k (FDRep k G) := { unit_scalars := unit_scalars k G }
  exact FiniteTensorCategory.ofExisting k (FDRep k G)

end CatLib.FiniteGroupRepresentations
