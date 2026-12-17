/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:41:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalBlockDimension

/-! # Restricting an exact pairing to a diagonal block -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalBlock
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits BlockMorita
open scoped Classical MonoidalLeftAction
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 4096

variable {A : Type*} [Category* A] [MultifusionCategory ℂ A]
    {U V : A} (u : Retract U (𝟙_ A)) (v : Retract V (𝟙_ A))
local notation "B" => Block u u
local notation "M" => Block u v
local notation "P" => block u v

open FusionCenter

private theorem row_inv (X : B) :
    (rowIso u u X).inv = (λ_ X.obj).inv ≫ u.r ▷ X.obj := by
  apply (cancel_epi (rowIso u u X).hom).mp
  rw [Iso.hom_inv_id, rowIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
    ← comp_whiskerRight, u.retract, id_whiskerRight]

private theorem column_inv (X : B) :
    (columnIso u ⟨X.obj,X.property.2⟩).inv = (ρ_ X.obj).inv ≫ X.obj ◁ u.r := by
  apply (cancel_epi (columnIso u ⟨X.obj,X.property.2⟩).hom).mp
  rw [Iso.hom_inv_id, columnIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
    ← whiskerLeft_comp, u.retract, whiskerLeft_id]

variable [Simple U]
attribute [local instance] blockFusion
variable {u} {X Y : Block u u}

/-- Cut the ambient cup and cap by the inclusion and projection of
the block unit. Both snake identities then restrict to the block. -/
@[instance_reducible] def diagonalPairing (a : ExactPairing (C := A) X.obj Y.obj) : ExactPairing (C := Block u u) X Y where
  coevaluation' := (block u u).homMk (u.i ≫ a.coevaluation')
  evaluation' := (block u u).homMk (a.evaluation' ≫ u.r)
  coevaluation_evaluation' := by
    apply (block u u).hom_ext
    change Y.obj ◁ (u.i ≫ a.coevaluation') ≫ (α_ _ _ _).inv ≫ (a.evaluation' ≫ u.r) ▷ Y.obj =
      (columnIso u ⟨Y.obj,Y.property.2⟩).hom ≫ (rowIso u u Y).inv
    rw [row_inv, columnIso_hom, whiskerLeft_comp, comp_whiskerRight]
    simp only [Category.assoc, reassoc_of% a.coevaluation_evaluation']
  evaluation_coevaluation' := by
    apply (block u u).hom_ext
    change (u.i ≫ a.coevaluation') ▷ X.obj ≫ (α_ _ _ _).hom ≫ X.obj ◁ (a.evaluation' ≫ u.r) =
      (rowIso u u X).hom ≫ (columnIso u ⟨X.obj,X.property.2⟩).inv
    rw [column_inv, rowIso_hom, comp_whiskerRight, whiskerLeft_comp]
    simp only [Category.assoc, reassoc_of% a.evaluation_coevaluation']

theorem diagonal_trace (a : ExactPairing (C := A) X.obj Y.obj) (b : ExactPairing (C := A) Y.obj X.obj) :
    pairingTrace ℂ (diagonalPairing (X := X) (Y := Y) a) (diagonalPairing b) =
      unitComponent ℂ u (End.of (a.coevaluation' ≫ b.evaluation')) := by
  rw [pairingTrace_eq_iff]
  apply (block u u).hom_ext
  change (u.i ≫ a.coevaluation') ≫ b.evaluation' ≫ u.r =
    unitComponent ℂ u (End.of (a.coevaluation' ≫ b.evaluation')) • 𝟙 U
  rw [unitComponent_spec, Category.assoc, Category.assoc]

/-- Squared norms in the diagonal block are the two endpoint traces
in the ambient multifusion category. -/
theorem diagonal_norm (J : B) [Simple J] (s : J ≅ (doubleDual B).obj J)
    (t : J.obj ≅ (doubleDual A).obj J.obj) :
    squaredNormOfIso ℂ s = blockNormOfIso ℂ u u t := by
  let a : ExactPairing J.obj (opposite J).obj := HasRightDual.exact (X := J.obj)
  let b : ExactPairing (opposite J).obj J.obj := reversePairing t
  rw [← pairingNorm_eq ℂ (diagonalPairing (X := J) (Y := opposite J) a) (diagonalPairing b) s,
    pairingNorm, diagonal_trace, diagonal_trace]
  rfl

variable (u)

/-- The intrinsic dimension of a diagonal fusion category agrees with the
sum over ambient labels supported on its unit at both ends. -/
theorem diagonal_dimension (s : ∀ i : SimpleClass B, i.rep ≅ (doubleDual B).obj i.rep) :
    categoricalDimOfIso ℂ s = blockDimension ℂ u u := by
  let := FiniteAbelianCategory.finite_simples (C := B) (k := ℂ)
  let := Fintype.ofFinite (SimpleClass B)
  let t (i : SimpleClass B) := (semisimple_iso_doubleDual ℂ
    (IsMultifusionCategory.semisimple (k := ℂ)) i.rep.obj).some
  rw [dimension_sum u u t]
  exact Finset.sum_congr rfl fun i _ => diagonal_norm i.rep (s i) (t i)

variable [Simple V]
/-- Formula (9.3) including both diagonal categories. -/
theorem categorical_dimension_eq (i : SimpleClass A) (hi : block u v i.rep)
    (s : ∀ j : SimpleClass B, j.rep ≅ (doubleDual B).obj j.rep)
    (t : ∀ j : SimpleClass (Block v v), j.rep ≅ (doubleDual (Block v v)).obj j.rep) :
    categoricalDimOfIso ℂ s = blockDimension ℂ u v ∧
      blockDimension ℂ u v = categoricalDimOfIso ℂ t := by
  rw [diagonal_dimension u s, diagonal_dimension v t]
  exact dimension_eq u v i hi

end CatLib.Frobenius.LocalBlock
