/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:41:28 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.Multiplicity
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Composition sewing through simple labels of a split semisimple category -/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple
open CategoryTheory Limits
open scoped Classical DirectSum TensorProduct

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
attribute [local instance] Abelian.hasFiniteBiproducts
local notation "L" => SimpleClass C

/-- The direct sum of tensor products of the two spaces meeting at a simple cut label. -/
abbrev SimpleChannels (X Y : C) := ⨁ i : L, (X ⟶ i.rep) ⊗[k] (i.rep ⟶ Y)

/-- Compose the two factors in each simple-label channel of a separating cut. -/
def compositionSew (X Y : C) : SimpleChannels k X Y →ₗ[k] (X ⟶ Y) :=
  DirectSum.toModule k _ _ fun i => TensorProduct.lift (Linear.comp (S := k) X i.rep Y)

/-- On a single pure tensor, sewing is composition of the underlying maps. -/
@[simp] theorem compositionSew_single {X Y : C} (i : L) (a : X ⟶ i.rep) (b : i.rep ⟶ Y) :
    compositionSew k X Y (DirectSum.lof k _ _ i (a ⊗ₜ[k] b)) = a ≫ b := by
  simp [compositionSew]

/-- A finite direct sum decomposition of the target gives a preimage for
every map under simple-channel sewing. -/
theorem compositionSew_surjective (X Y : C) (sY : IsFiniteSemisimple Y) :
    Function.Surjective (compositionSew k X Y) := by
  obtain ⟨n, v, ⟨e⟩⟩ := sY.exists_rep_decomposition
  let S := fun j => (v j).rep
  intro a
  refine ⟨∑ j, DirectSum.lof k _ _ (v j)
    ((a ≫ e.hom ≫ biproduct.π S j) ⊗ₜ[k] (biproduct.ι S j ≫ e.inv)), ?_⟩
  simp only [map_sum, compositionSew_single, Category.assoc]
  simp only [← Preadditive.comp_sum, ← Category.assoc (biproduct.π S _),
    ← Preadditive.sum_comp, biproduct.total, Category.id_comp, Iso.hom_inv_id, Category.comp_id]

/-- For finitely many split simple classes, the composition map is a linear
isomorphism. Only the target needs a finite semisimple decomposition. -/
def compositionSewEquiv [Fintype L] [LocallyFinite k C]
    (split : ∀ i : L, Module.finrank k (i.rep ⟶ i.rep) = 1)
    (X Y : C) (sY : IsFiniteSemisimple Y) : SimpleChannels k X Y ≃ₗ[k] (X ⟶ Y) := by
  let T (i : L) := (X ⟶ i.rep) ⊗[k] (i.rep ⟶ Y)
  have : Module.Finite k (SimpleChannels k X Y) :=
    Module.Finite.equiv (DirectSum.linearEquivFunOnFintype k L T).symm
  have surj := compositionSew_surjective k X Y sY
  apply LinearEquiv.ofBijective (compositionSew k X Y)
  refine ⟨?_, surj⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr surj
  obtain ⟨n, v, ⟨e⟩⟩ := sY.exists_rep_decomposition
  unfold SimpleChannels
  rw [Module.finrank_directSum]
  refine Eq.trans ?_ (show Module.finrank k (X ⟶ Y) = ∑ j, Module.finrank k (X ⟶ (v j).rep)
    from hom_finrank_map_of_decomposition k e (𝟭 C) X).symm
  simp only [Module.finrank_tensorProduct, SimpleClass.finrank_hom_of_decomposition k v e,
    split, mul_one]
  calc
    _ = ∑ i : L, ∑ j : Fin n, if v j = i then Module.finrank k (X ⟶ i.rep) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      simp [← Finset.sum_filter, Fintype.card_subtype, Nat.mul_comm]
    _ = _ := by rw [Finset.sum_comm]; simp

end CatLib.Semisimple
