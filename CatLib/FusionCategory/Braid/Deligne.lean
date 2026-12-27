/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:43:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ExteriorPower
public import CatLib.TensorCategory.Deligne
public import Mathlib.RepresentationTheory.Intertwining

/-! # Multiplicity representations of braided Deligne products

The multiplicity space of a tensor power of an exterior pair carries
the diagonal braid action on the tensor product of the multiplicity
spaces of its factors. In particular this applies to the product of
two Fibonacci categories in the small-rank anyon question (R410).
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DiskMap
open CategoryTheory ArtinBraid BraidPadding Representation
open scoped CategoryTheory.Prod TensorProduct
attribute [local instance] productBraiding
set_option backward.isDefEq.respectTransparency false

universe v
variable {k : Type*} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FusionCategory k C] [BraidedCategory C] [FusionCategory k D] [BraidedCategory D]
    [FusionCategory k E] [BraidedCategory E]
    (T : C × D ⥤ E) [T.Braided] (X A : C) (Y B : D) (n : ℕ)

/-- The diagonal action of the braid group on the tensor of two multiplicity spaces. -/
abbrev diagonalAction (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [BraidedCategory C] [FusionCategory k D] [BraidedCategory D]
    (X A : C) (Y B : D) (n : ℕ) :=
  Representation.tprod (braidMultiplicityAction k X A n) (braidMultiplicityAction k Y B n)

/-- Any linear comparison with the exterior Hom formula on pure tensors
intertwines the full actions, including inverses. -/
theorem exterior_intertwines
    (e : (A ⟶ word X n) ⊗[k] (B ⟶ word Y n) ≃ₗ[k]
      (T.obj (A,B) ⟶ word (T.obj (X,Y)) n))
    (he : ∀ x y, e (x ⊗ₜ[k] y) = T.map (x ×ₘ y) ≫ (powerIso T X Y n).inv)
    (b : GroupOn n) (z : (A ⟶ word X n) ⊗[k] (B ⟶ word Y n)) :
    e (diagonalAction k X A Y B n b z) =
      braidMultiplicityAction k (T.obj (X,Y)) (T.obj (A,B)) n b (e z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul x y =>
    have h := power_square T X Y b
    unfold Square at h
    rw [diagonalAction, tprod_apply, TensorProduct.map_tmul, he, he]
    apply (cancel_mono (powerIso T X Y n).hom).mp
    change (T.map ((x ×ₘ y) ≫ (move X b ×ₘ move Y b)) ≫ _) ≫ _ =
      ((_ ≫ _) ≫ move (T.obj (X,Y)) b) ≫ _
    rw [Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, Category.assoc, ← h, Iso.inv_hom_id_assoc]

/-- The exterior action is a tensor product for every braided Deligne presentation. -/
def exteriorEquiv (h : TensorCategory.IsDeligneProduct k T) :
    (diagonalAction k X A Y B n).Equiv
      (braidMultiplicityAction k (T.obj (X,Y)) (T.obj (A,B)) n) := by
  let e := (h.exists_homEquiv A (word X n) B (word Y n)).choose
  let f := e ≪≫ₗ Linear.homCongr k (Iso.refl _) (powerIso T X Y n).symm
  refine Representation.Equiv.mk f fun b => LinearMap.ext fun z =>
    exterior_intertwines T X A Y B n f ?_ b z
  intro x y
  simp only [f, LinearEquiv.trans_apply, Linear.homCongr_apply, Iso.refl_inv, Category.id_comp,
    Iso.symm_hom]
  rw [show e (x ⊗ₜ[k] y) = _ from (h.exists_homEquiv A (word X n) B (word Y n)).choose_spec x y]

end CatLib.Frobenius.DiskMap
