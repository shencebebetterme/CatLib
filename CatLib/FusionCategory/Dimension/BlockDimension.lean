/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:55:36 +08:00
-/
module

public import CatLib.TensorCategory.Module.BlockMoritaTensor
public import CatLib.FusionCategory.Dimension.TotalPositivity
public import Mathlib.CategoryTheory.MorphismProperty.Retract

/-! # The categorical dimension of a diagonal multifusion component

The full subcategory supported on a simple summand of the unit on both
sides is fusion. Its tensor product is the ambient one and its unit is the
chosen summand. Thus its categorical dimension is nonzero in characteristic
zero (the diagonal case of EGNO 7.21.12).
-/

@[expose] public section
noncomputable section
namespace CatLib.BlockMorita

open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C]

section Support
variable [MonoidalCategory C] {U V : C} (u : Retract U (𝟙_ C)) (v : Retract V (𝟙_ C))

/-- A retract of an object in a given block is supported on the same two summands. -/
theorem block_of_retract {A B : C} (r : Retract A B) (b : block u v B) : block u v A :=
  ⟨MorphismProperty.of_retract (P := MorphismProperty.isomorphisms C)
    (((tensoringLeft C).map u.i).retractArrowApp r) b.1,
   MorphismProperty.of_retract (P := MorphismProperty.isomorphisms C)
    (((tensoringRight C).map v.i).retractArrowApp r) b.2⟩

end Support

variable (k : Type*) [Field k] [MultifusionCategory k C] [IsAlgClosed k]
    {U : C} [Simple U] (u : Retract U (𝟙_ C))

/-- The diagonal block with unit `U` is a fusion category. -/
@[instance_reducible] def blockFusion : FusionCategory k (Block u u) := by
  letI := blockFiniteTensor k u
  let P := block u u
  have simple (A : Block u u) [Simple A.obj] : Simple A := by
    constructor
    intro B f mono
    constructor
    · intro iso z
      have iso' : IsIso (P.ι.map f) := Functor.map_isIso _ _
      exact id_nonzero A.obj (by simpa [z] using (asIso (P.ι.map f)).inv_hom_id.symm)
    · intro nz
      have hn : f.hom ≠ 0 := fun eq => nz (P.hom_ext eq)
      let : Epi f.hom := epi_of_nonzero_to_simple hn
      let := (IsMultifusionCategory.semisimple (k := k) B.obj).isSplitEpi f.hom
      let : IsSplitEpi f := ⟨⟨P.homMk (section_ f.hom), P.hom_ext (IsSplitEpi.id _)⟩⟩
      exact isIso_of_mono_of_isSplitEpi f
  have ss (X : Block u u) : IsFiniteSemisimple X := by
    obtain ⟨n,V,hV,⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := k) X.obj
    let W (i : Fin n) : Block u u := ⟨V i, block_of_retract u u
      (⟨biproduct.ι V i ≫ e.inv, e.hom ≫ biproduct.π V i, by simp⟩ : Retract (V i) X.obj)
      X.property⟩
    let (i : Fin n) : Simple (W i).obj := hV i
    refine ⟨n,W,fun i => simple (W i), ⟨P.ι.preimageIso (e ≪≫ (P.ι.mapBiproduct W).symm)⟩⟩
  let : IsMultifusionCategory k (Block u u) := { semisimple := ss }
  let : IsFusionCategory k (Block u u) := {}
  exact FusionCategory.ofExisting k _

/-- EGNO 7.21.12 for a diagonal block. No indecomposability is required. -/
theorem diagonal_dimension_ne_zero [CharZero k] :
    letI := blockFusion k u
    ∀ s : ∀ i : SimpleClass (Block u u), i.rep ≅ (doubleDual _).obj i.rep,
      categoricalDimOfIso k s ≠ 0 := by
  let := blockFusion k u
  exact FusionCenter.categoricalDimOfIso_ne_zero k

end CatLib.BlockMorita
