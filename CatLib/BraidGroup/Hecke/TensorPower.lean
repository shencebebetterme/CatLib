/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:48:23 +08:00
-/
module

public import CatLib.BraidGroup.Hecke.Representation
public import Mathlib.CategoryTheory.Monoidal.Linear

/-! # Hecke actions on tensor powers

A local quadratic skein relation on a single self-braiding induces the
corresponding type A Hecke action on every tensor power with arbitrary
leftmost tensor factor. -/

@[expose] public section
noncomputable section
namespace CatLib.ArtinBraid
open CategoryTheory MonoidalCategory

variable {R : Type*} [CommRing R] {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [Preadditive C] [Linear R C] [MonoidalPreadditive C]
    [MonoidalLinear R C] {X : C} {a b : R}
    (h : (β_ X X).hom - b • (β_ X X).inv = a • 𝟙 (X ⊗ X)) (V : C)

local notation "P" => InvolutiveCrossing.power (tensorRight X) V
set_option backward.isDefEq.respectTransparency false
include h in
/-- The local skein relation propagates to every placed crossing. -/
theorem crossing_skein (n i : ℕ) (hi : i + 1 < n) :
    (crossing X V n i).hom - b • (crossing X V n i).inv = a • 𝟙 (P n) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      have e := congrArg (fun t => (α_ (P m) X X).hom ≫
          (tensorLeft (P m)).map t ≫ (α_ (P m) X X).inv) h
      have q : (tensorLeft (P m)).map (𝟙 (X ⊗ X)) = 𝟙 ((P m) ⊗ (X ⊗ X)) :=
        (tensorLeft (P m)).map_id _
      simpa only [Functor.map_sub, Functor.map_smul, q,
        Category.id_comp, Linear.smul_comp, Linear.comp_smul, Preadditive.sub_comp,
        Preadditive.comp_sub, Iso.hom_inv_id, crossing, lastCrossing, Iso.trans_hom,
        Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc] using! e
    | succ i =>
      have e := congrArg (tensorRight X).map (ih i (by omega))
      rw [Functor.map_sub, Functor.map_smul, Functor.map_smul, CategoryTheory.Functor.map_id] at e
      exact e

include h in
theorem action_quadratic (n : ℕ) (i : Fin (n-1)) :
    let ρ := Aut.toEnd.comp (action X V n)
    ρ (generator n i) * ρ (generator n i) =
      a • ρ (generator n i) + algebraMap R (End (P n)) b := by
  dsimp only
  rw [Algebra.algebraMap_eq_smul_one, MonoidHom.comp_apply, action_generator]
  apply End.ext
  change (crossing X V n i).hom ≫ (crossing X V n i).hom =
      a • (crossing X V n i).hom + b • 𝟙 _
  have e := congrArg (· ≫ (crossing X V n i).hom) (crossing_skein h V n i (by omega))
  rw [Preadditive.sub_comp, Linear.smul_comp, Iso.inv_hom_id, Linear.smul_comp,
    Category.id_comp] at e
  exact sub_eq_iff_eq_add.mp e

/-- The Hecke algebra acts on the tensor power via the canonical braid action. -/
def heckeAction (n : ℕ) : HeckeAlgebra R a b n →ₐ[R] End (P n) :=
  HeckeAlgebra.liftBraid a b (Aut.toEnd.comp (action X V n)) (action_quadratic h V n)

@[simp] theorem heckeAction_T (n : ℕ) (i : Fin (n - 1)) :
    (heckeAction h V n (HeckeAlgebra.T a b i)).asHom = (crossing X V n i).hom := by
  rw [heckeAction, HeckeAlgebra.liftBraid_T, MonoidHom.comp_apply, action_generator]
  rfl

@[simp] theorem heckeAction_braid [Invertible b] (n : ℕ) (x : GroupOn n) :
    (heckeAction h V n (HeckeAlgebra.braid a b n x)).asHom = (action X V n x).asIso.hom :=
  congrArg End.asHom (DFunLike.congr_fun
    (HeckeAlgebra.liftBraid_comp a b _ (action_quadratic h V n)) x)

end CatLib.ArtinBraid
