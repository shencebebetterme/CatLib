/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:31:11 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.ColorNaturality
public import CatLib.RepresentationTheory.PartitionDiagram.DeligneRep
public import CatLib.CategoryTheory.Linear.CompletedBraided

/-! # The symmetric monoidal interpolation functor

On pure tensors the comparison multiplies the two functions after
restricting a coloring to the two sets of positions. Its coherence
identities are the associativity, unit and symmetry of multiplication.
The additive and idempotent completions preserve this comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory MonoidalCategory
open scoped TensorProduct Classical Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (k : Type) [Field k] (n : ℕ)
local notation "J" => specialize k n

def applyRow {A B : Row (n:k)} (f : A ⟶ B) (v : (A → Fin n) → k) : (B → Fin n) → k :=
  v ᵥ* evaluate k n f

theorem applyRow_relabel {A B : Row (n:k)} (e : A ≃ B) (v : (A → Fin n) → k)
    (y : B → Fin n) : applyRow k n (relabel e) v y = v (y ∘ e) := relabel_apply k n e v y

instance specializeMonoidal : (J).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := emptyIso k n
  μIso := combineIso k n
  μIso_hom_natural_left := fun f X => by
    have e := tensor_natural k n f (𝟙 X)
    rw [(J).map_id, tensorHom_id, tensorHom_id] at e
    exact e
  μIso_hom_natural_right := fun X f => by
    have e := tensor_natural k n (𝟙 X) f
    rw [(J).map_id, id_tensorHom, id_tensorHom] at e
    exact e
  associativity := fun X Y Z => by
    apply Action.Hom.ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply TensorProduct.ext_threefold
    intro u v w
    change applyRow k n (α_ X Y Z).hom (combine k n (X ⊗ Y).carrier Z
      (combine k n X Y (u ⊗ₜ[k] v) ⊗ₜ[k] w)) =
      combine k n X (Y ⊗ Z).carrier (u ⊗ₜ[k] combine k n Y Z (v ⊗ₜ[k] w))
    funext z
    rw [assoc_hom]
    erw [applyRow_relabel, combine_tmul, combine_tmul, combine_tmul, combine_tmul]
    exact mul_assoc _ _ _
  left_unitality := fun X => by
    apply Action.Hom.ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a v
    change (a : k) • (v : (X → Fin n) → k) =
      applyRow k n (λ_ X).hom (combine k n (𝟙_ (Row (n:k))).carrier X (emptyEquiv k n a ⊗ₜ[k] v))
    funext x
    rw [left_hom]
    erw [applyRow_relabel, combine_tmul]
    rfl
  right_unitality := fun X => by
    apply Action.Hom.ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro v a
    change (a : k) • (v : (X → Fin n) → k) =
      applyRow k n (ρ_ X).hom (combine k n X (𝟙_ (Row (n:k))).carrier (v ⊗ₜ[k] emptyEquiv k n a))
    funext x
    rw [right_hom]
    erw [applyRow_relabel, combine_tmul]
    exact mul_comm _ _ }

instance specializeBraided : (J).Braided where
  braided X Y := by
    apply Action.Hom.ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro v w
    change applyRow k n (crossing X Y).hom (combine k n X Y (v ⊗ₜ[k] w)) =
      combine k n Y X (w ⊗ₜ[k] v)
    funext y
    rw [cross_hom]
    erw [applyRow_relabel, combine_tmul, combine_tmul]
    exact mul_comm _ _

attribute [local instance] Limits.HasFiniteBiproducts.of_hasFiniteProducts

/-- The tensor comparison extends through finite sums and splitting
idempotents. In particular it is defined on all of Deligne's category. -/
instance interpolateBraided : (interpolate k n).Braided := by
  let := representationsSplit k n
  exact AdditiveEnvelope.completeBraided (specialize k n)

end CatLib.PartitionDiagram
