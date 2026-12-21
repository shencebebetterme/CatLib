/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:41:30 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Nondegenerate
public import CatLib.FusionCategory.BraidedEmbedding

/-! # Transporting braided embeddings into the even component -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] {f : C} (hf : IsFermion f)
variable (nd : IsMugerNondegenerate C)
open DeligneTensorProduct
set_option synthInstance.maxSize 4096

variable {D : Type 1} [Category.{0} D] [BraidedFusionCategory ℂ D]
variable (i : LinearBraidedEmbedding ℂ D C) (p : ∀ X, Centralizes f (i.F.obj X))
open Functor.Monoidal Functor.LaxMonoidal

def liftEven : D ⥤ Piece hf where
  obj X := even hf _ (p X)
  map g := Piece.lift (i.F.map g)
  map_id X := Piece.ext (i.F.map_id X)
  map_comp g h := Piece.ext (i.F.map_comp g h)

instance : (liftEven hf i p).Additive where map_add := fun {_ _ g h} => Piece.ext (i.F.map_add (f := g) (g := h))
instance : (liftEven hf i p).Linear ℂ where map_smul := fun g z => Piece.ext (i.F.map_smul z g)

instance : (liftEven hf i p).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := Piece.iso (εIso i.F)
  μIso := fun X Y => Piece.iso (μIso i.F X Y)
  μIso_hom_natural_left := fun g Y => by
    apply Piece.ext
    simp only [Piece.hom_comp,← tensorHom_id]
    erw [Piece.on]
    simpa only [← tensorHom_id] using! μ_natural_left i.F g Y
  μIso_hom_natural_right := fun X g => by
    apply Piece.ext
    simp only [Piece.hom_comp,← id_tensorHom]
    erw [Piece.on]
    simpa only [← id_tensorHom] using! μ_natural_right i.F X g
  associativity := fun X Y Z => by
    apply Piece.ext
    simp only [Piece.hom_comp,← tensorHom_id,← id_tensorHom]
    repeat erw [Piece.on]
    simpa only [← tensorHom_id,← id_tensorHom] using! Functor.LaxMonoidal.associativity i.F X Y Z
  left_unitality := fun X => by
    apply Piece.ext
    simp only [Piece.hom_comp,← tensorHom_id]
    erw [Piece.on]
    simpa only [← tensorHom_id] using! Functor.LaxMonoidal.left_unitality i.F X
  right_unitality := fun X => by
    apply Piece.ext
    simp only [Piece.hom_comp,← id_tensorHom]
    erw [Piece.on]
    simpa only [← id_tensorHom] using! Functor.LaxMonoidal.right_unitality i.F X }

instance : (liftEven hf i p).Braided where
  braided X Y := Piece.ext (Functor.LaxBraided.braided (F := i.F) X Y)

def embedding : LinearBraidedEmbedding ℂ D (Total hf nd) where
  F := liftEven hf i p ⋙ includePiece hf nd
  ff := by
    have h : (liftEven hf i p).FullyFaithful :=
      { preimage := fun g => i.ff.preimage (Piece.hom g)
        map_preimage := fun g => Piece.ext (i.ff.map_preimage _)
        preimage_map := fun g => i.ff.preimage_map _ }
    exact h.comp (Functor.FullyFaithful.ofFullyFaithful _)

end CatLib.Fermionic.Zest