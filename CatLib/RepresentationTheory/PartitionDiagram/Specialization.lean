/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:12:36 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.Evaluation
public import Mathlib.RepresentationTheory.FDRep
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Interpolation into finite-dimensional representations of Sₙ

The action on functions on a row of colors is by precomposition with the
inverse permutation. Matrices act on the right, in diagram order.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory
open scoped Classical Matrix
set_option backward.isDefEq.respectTransparency false

variable (k : Type) [Field k] (n : ℕ) {A B : Type}

/-- The ordinary tensor power of the permutation representation in the
basis of colorings of the row. -/
def colorAction (A : Type) : Representation k (Equiv.Perm (Fin n)) ((A → Fin n) → k) where
  toFun σ := {
    toFun := fun v x => v (σ.symm ∘ x)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem action_single [Fintype A] (σ : Equiv.Perm (Fin n)) (x : A → Fin n) :
    colorAction k n A σ (Pi.single x 1) = Pi.single (σ ∘ x) 1 := by
  funext y
  change (Pi.single x 1 : (A → Fin n) → k) (σ.symm ∘ y) = _
  have iff : σ.symm ∘ y = x ↔ y = σ ∘ x := by
    constructor
    · intro h
      rw [← h, ← Function.comp_assoc, Equiv.self_comp_symm, Function.id_comp]
    · rintro rfl
      rw [← Function.comp_assoc, Equiv.symm_comp_self, Function.id_comp]
  simp only [Pi.single_apply, iff]

variable [Fintype A] [Fintype B]

omit [Fintype B] in
theorem comm_of_invariant (M : Matrix (A → Fin n) (B → Fin n) k) (h : Invariant k n M)
    (σ : Equiv.Perm (Fin n)) :
    M.vecMulLinear.comp (colorAction k n A σ) =
      (colorAction k n B σ).comp M.vecMulLinear := by
  apply (Pi.basisFun k (A → Fin n)).ext
  intro x
  rw [Pi.basisFun_apply]
  change M.vecMulLinear (colorAction k n A σ (Pi.single x 1)) =
    colorAction k n B σ (M.vecMulLinear (Pi.single x 1))
  rw [action_single, Matrix.vecMulLinear_apply, Matrix.single_vecMul, one_smul,
    Matrix.vecMulLinear_apply, Matrix.single_vecMul, one_smul]
  funext y
  have e := h σ x (σ.symm ∘ y)
  rw [← Function.comp_assoc, Equiv.self_comp_symm, Function.id_comp] at e
  exact e

omit [Fintype B] in
theorem invariant_of_comm (f : ((A → Fin n) → k) →ₗ[k] ((B → Fin n) → k))
    (h : ∀ σ v, f (colorAction k n A σ v) = colorAction k n B σ (f v)) :
    Invariant k n (LinearMap.toMatrixRight' f) := by
  intro σ x y
  change f (Pi.single (σ ∘ x) 1) (σ ∘ y) = f (Pi.single x 1) y
  rw [← action_single, h]
  change f (Pi.single x 1) (σ.symm ∘ σ ∘ y) = _
  rw [← Function.comp_assoc, Equiv.symm_comp_self, Function.id_comp]

def specializeMap (f : Diagrams k A B) :
    FDRep.of (colorAction k n A) ⟶ FDRep.of (colorAction k n B) where
  hom := InducedCategory.homMk (ModuleCat.ofHom (evaluate k n f).vecMulLinear)
  comm σ := by
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    exact comm_of_invariant k n _ (evaluate_invariant k n f) σ

/-- Integer evaluation on tensor powers, before completion. -/
def specialize : Row (n : k) ⥤ FDRep k (Equiv.Perm (Fin n)) where
  obj X := FDRep.of (colorAction k n X)
  map f := specializeMap k n f
  map_id X := by
    apply Action.Hom.ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    change (evaluate k n (Finsupp.single (graph (Equiv.refl X)) 1)).vecMulLinear = LinearMap.id
    rw [evaluate_id]
    ext v i
    simp
  map_comp {X Y Z} f g := by
    apply Action.Hom.ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    change (evaluate k n (glue (n:k) f g)).vecMulLinear =
      (evaluate k n g).vecMulLinear.comp (evaluate k n f).vecMulLinear
    rw [evaluate_glue]
    exact Matrix.toLinearMapRight'_mul _ _

instance : (specialize k n).Additive where
  map_add {X Y} f g := by
    apply Action.Hom.ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    change Diagrams k X Y at f g
    change (evaluate k n (f + g)).vecMulLinear =
      (evaluate k n f).vecMulLinear + (evaluate k n g).vecMulLinear
    rw [map_add]
    exact Matrix.toLinearMapRight'.map_add _ _

instance : (specialize k n).Full where
  map_surjective {X Y} f := by
    let L : ((X → Fin n) → k) →ₗ[k] ((Y → Fin n) → k) := f.hom.hom.hom
    have comm (σ) (v) : L (colorAction k n X σ v) = colorAction k n Y σ (L v) :=
      DFunLike.congr_fun (congrArg (fun g => g.hom.hom) (f.comm σ)) v
    obtain ⟨d, hd⟩ := exists_evaluate k n _ (invariant_of_comm k n L comm)
    refine ⟨d, ?_⟩
    apply Action.Hom.ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    change (evaluate k n d).vecMulLinear = L
    rw [hd]
    exact LinearEquiv.symm_apply_apply LinearMap.toMatrixRight' L

theorem specialize_orbit_zero_iff {X Y : Row (n:k)} (P : Setoid (X ⊕ Y)) :
    (specialize k n).map (X := X) (Y := Y) (orbit k P) = 0 ↔
      n < Nat.card (Quotient P) := by
  rw [← orbit_killed_iff k n]
  constructor
  · intro h
    apply Matrix.toLinearMapRight'.injective
    rw [map_zero]
    exact congrArg (fun f => f.hom.hom.hom) h
  · intro h
    apply Action.Hom.ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    change (evaluate k n (orbit k P)).vecMulLinear = 0
    rw [h]
    exact Matrix.toLinearMapRight'.map_zero

theorem specialize_not_faithful : ¬ (specialize k n).Faithful := by
  intro h
  let X : Row (n:k) := ⟨Fin (n+1)⟩
  let P : Setoid (X ⊕ X) := ⊥
  have large : n < Nat.card (Quotient P) := by
    let f (a : Fin (n+1)) : Quotient P := Quotient.mk _ (Sum.inl a)
    have inj : Function.Injective f := fun a b e =>
      Sum.inl.inj (show (Sum.inl a : X ⊕ X) = Sum.inl b from Quotient.exact e)
    exact lt_of_lt_of_le (by rw [Nat.card_fin]; omega) (Nat.card_le_card_of_injective f inj)
  have e := (specialize_orbit_zero_iff k n P).mpr large
  rw [← (specialize k n).map_zero] at e
  exact orbit_ne_zero k P ((specialize k n).map_injective e)

end CatLib.PartitionDiagram
