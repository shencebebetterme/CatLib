/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:29:31 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.BlockDimension
public import CatLib.TensorCategory.Module.BlockMoritaFaithful

/-! # Simple objects in all blocks of an indecomposable multifusion category

The column at the second endpoint is faithful. Acting by the first unit
summand on a suitable column object gives a nonzero object in the desired
block, and its simple subobjects split off.
-/

@[expose] public section
noncomputable section
namespace CatLib.BlockMorita
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [MultifusionCategory k C]
    {U V : C} [Simple U] [Simple V] (u : Retract U (𝟙_ C)) (v : Retract V (𝟙_ C))

/-- Every pair of simple unit summands in an indecomposable multifusion
category supports a simple object. -/
theorem exists_simple_in_block (hc : IsIndecomposableMultitensorCategory C) :
    ∃ i : SimpleClass C, block u v i.rep := by
  obtain ⟨m,hm⟩ := column_faithful k v hc U ⟨u⟩
  let X := U ⊗ m.obj
  have hn : ¬ IsZero X := by
    intro hz
    apply hm
    rw [IsZero.iff_id_eq_zero]
    apply (column v).ι.map_injective
    exact hz.eq_of_src _ _
  have hx : block u v X := by
    refine ⟨?_, (U ⊙ₗ m).property⟩
    have := unit_row k u
    dsimp [X]
    rw [whiskerRight_tensor]
    infer_instance
  obtain ⟨S,s,f,mf⟩ := (LocallyFinite.finite_length (k := k) X).exists_simple_mono hn
  let := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) S
  let := injective_of_projective S
  let r : Retract S X := ⟨f, Injective.factorThru (𝟙 S) f, Injective.comp_factorThru _ _⟩
  exact ⟨SimpleClass.of S, block_of_retract u v (Retract.ofIso (SimpleClass.repOfIso S)) (block_of_retract u v r hx)⟩

end CatLib.BlockMorita
