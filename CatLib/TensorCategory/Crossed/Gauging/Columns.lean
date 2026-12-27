/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:16:49 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.MarkedTransport

/-! # Respecting the marking after change of scalars

The free-module isomorphism over a braided functor sends a column of
the target representation to the image of the same source column.
This is the naturality square at the equivariant matrix coefficient
`δₓ ↦ ρ(x)v ⊗ δₓ`.
-/

@[expose] public section
noncomputable section
namespace CatLib.Gauging.Marked.Hom

open CategoryTheory MonoidalCategory BraidedCategory RightModules
open FiniteGroupRepresentations GaloisAlgebra Deequivariantization
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe v w u
variable {k G : Type u} [Field k] [Group G] [Fintype G]
    {X Y : Marked.{v,w} k G} (F : X ⟶ Y)

local notation "U" => X.inclusion
local notation "W" => Y.inclusion
local notation "T" => F.toFunctor
local notation "R" => Mon.X (functionAlgebra k G)

/-- The marking intertwines the column maps on the two free modules. -/
theorem change_column (V : FDRep k G) (v : V) :
    (moduleColumn W V v).f ≫ F.square.hom.app V ▷ Y.functions.X ≫
      (T).obj ((U).obj V) ◁ F.functionIso.hom.hom ≫ μ (T) ((U).obj V) X.functions.X =
    F.functionIso.hom.hom ≫ (T).map (moduleColumn U V v).f := by
  erw [functionIso_hom, ← MonoidalCategory.tensorHom_def_assoc]
  have h := F.monoidal.tensor V R
  rw [comp_μ] at h
  change ((W).map (column V v) ≫ δ (W) V R) ≫ _ =
    F.square.hom.app R ≫ (T).map ((U).map (column V v) ≫ δ (U) V R)
  erw [Category.assoc, (T).map_comp, ← Category.assoc (F.square.hom.app _),
    ← F.square.hom.naturality, Category.assoc]
  apply (cancel_mono ((T).map (μ (U) V R))).mp
  simp only [Category.assoc, ← Functor.map_comp, δ_μ]
  erw [(T).map_id, Category.comp_id, ← h, ← Category.assoc (δ _ _ _), δ_μ, Category.id_comp]

end CatLib.Gauging.Marked.Hom
