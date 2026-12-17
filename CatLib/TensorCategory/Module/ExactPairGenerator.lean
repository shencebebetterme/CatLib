/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:52:55 +08:00
-/
module

public import CatLib.TensorCategory.Module.RankOneYoneda
public import CatLib.CategoryTheory.Abelian.FiniteWattsEvaluation
public import CatLib.CategoryTheory.Abelian.FiniteRightAdjoint

/-! # Rank-one generators of the dual category (EGNO 7.17.4)

On an exact module category, the internal Hom with source X is right
exact. If X is a separator, the counit of the rank-one adjunction at
every module endofunctor Y is an epimorphism. This gives a single
rank-one presentation for testing dominance after restriction.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory

open CategoryTheory MonoidalCategory Limits MonoidalOpposite
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] {C M : Type*} [Category* C] [FiniteMultitensorCategory k C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] (exactM : IsExactModuleAction C M)
    (X : M) (sep : IsSeparator X) (Y : DualModuleCategory C M k)

include sep in
/-- A module transformation out of a right exact functor is determined at a separator. -/
theorem ext_of_separator {W : DualModuleCategory C M k} (f g : Y ⟶ W)
    (h : f.unmop.hom.hom.app X = g.unmop.hom.hom.app X) : f = g := by
  let : PreservesFiniteColimits Y.unmop.obj.toFunctor := Y.unmop.property.1
  let : Y.unmop.obj.toFunctor.Additive := rightExactFunctor_le_additiveFunctor _ _ _ Y.unmop.property.1
  have gen : GeneratesByFiniteSums X := fun m => ⟨_, _, FiniteRightAdjoint.epi_basisDesc k X m sep⟩
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  exact TensorPresentation.natTrans_ext X gen h

include sep in
/-- The universal arrow corresponding to the identity on Y(X) is epic. -/
theorem exists_epi_rankOne :
    ∃ (Z : M) (p : rankOne (orbitRightAdjointData k exactM X).1 Z ⟶ Y), Epi p := by
  let d := (orbitRightAdjointData k exactM X).2
  let Z := Y.unmop.obj.toFunctor.obj X
  let p := (rankOneHomEquiv d Z Y).symm (𝟙 Z)
  refine ⟨Z, p, ⟨?_⟩⟩
  intro W f g h
  apply ext_of_separator k X sep Y
  have he := congrArg (rankOneHomEquiv d Z W) h
  rw [rankOneHomEquiv_naturality, rankOneHomEquiv_naturality,
    show rankOneHomEquiv d Z Y p = 𝟙 Z from Equiv.apply_symm_apply _ _,
    Category.id_comp, Category.id_comp] at he
  exact he

end CatLib.DualModuleCategory
