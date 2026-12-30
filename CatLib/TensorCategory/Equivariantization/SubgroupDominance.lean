/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:26:31 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Subgroup
public import CatLib.TensorCategory.Equivariantization.Dominance

/-! # Dominance of restriction in equivariantization

The orbit sum over the subgroup embeds in the restriction of the whole orbit
sum. The unit of coinduction then embeds every subgroup-equivariant object
into the restriction of an induced object.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory Limits CategoricalGroupAction
open scoped SubgroupAction
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {G : Type*} [Group G] [Finite G] (H : Subgroup G) {C : Type*} [Category* C]
  [Abelian C] [CategoricalGroupAction G C]

/-- Inclusion of the summands indexed by the subgroup. -/
def inductionInclusion (X : C) :
    (induction H C).obj X ⟶ (restrict H C).obj ((induction G C).obj X) where
  hom := biproduct.desc (fun h : H => biproduct.ι (orbit G X) (h : G))
  comm g := by
    let j : (⨁ orbit H X) ⟶ (⨁ orbit G X) :=
      biproduct.desc (fun h : H => biproduct.ι (orbit G X) (h : G))
    change (inductionAction X g).hom ≫ j =
      (act C g).map j ≫ (inductionAction X (g : G)).hom
    apply mapBiproduct_ext (act C g) (orbit H X)
    intro h
    rw [ι_inductionAction_assoc, ← Category.assoc ((act C g).map _)
      ((act C g).map _), ← Functor.map_comp]
    simp only [j, biproduct.ι_desc]
    exact (ι_inductionAction X (g : G) (h : G)).symm

/-- The identity summand of the subgroup is the identity summand of the group. -/
@[reassoc] theorem inductionInclusion_π (X : C) :
    (inductionInclusion H X).hom ≫ inductionπ G X = inductionπ H X := by
  apply biproduct.hom_ext'
  intro h
  change biproduct.ι (orbit H X) h ≫
    biproduct.desc (fun h : H => biproduct.ι (orbit G X) (h : G)) ≫ _ = _
  rw [biproduct.ι_desc_assoc, inductionπ, inductionπ]
  by_cases e : h = 1
  · subst h
    rw [biproduct.ι_π_self_assoc]
    exact biproduct.ι_π_self_assoc (orbit G X) 1 ((oneIso G C).hom.app X)
  · have ne : (h : G) ≠ 1 := fun p => e (Subtype.ext p)
    rw [biproduct.ι_π_ne_assoc _ ne, biproduct.ι_π_ne_assoc _ e, zero_comp, zero_comp]

variable (C) in
/-- Restriction to a subgroup of a finite group is dominant. -/
theorem dominant_restrict : IsDominant (restrict H C) := by
  intro Y
  let j : Y ⟶ (restrict H C).obj ((induction G C).obj Y.obj) :=
    inductionLift (Y := Y) (𝟙 Y.obj) ≫ inductionInclusion H Y.obj
  refine ⟨(induction G C).obj Y.obj, Y, j, 𝟙 Y, ?_, inferInstance⟩
  have split : j.hom ≫ inductionπ G Y.obj = 𝟙 Y.obj := by
    simp only [j, comp_hom, Category.assoc, inductionInclusion_π, inductionLift_π]
  apply (forget H C).mono_of_mono_map
  change Mono j.hom
  exact mono_of_mono_fac split

end CatLib.EquivariantObject
