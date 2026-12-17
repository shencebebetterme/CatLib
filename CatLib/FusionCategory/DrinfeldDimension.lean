/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:21:27 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.TensorCategory.Ribbon.Spherical
public import CatLib.TensorCategory.Pivotal.SimpleDimension
public import CatLib.FusionCategory.Center.Balancing

/-! # The Drinfeld trace of centralizing objects

The trace of the canonical map to the bidual is invariant under braided tensor
functors. It is multiplicative on any pair whose double braiding is trivial.
These facts detect the action of a transparent fermion on simple objects
without choosing a pivotal structure (EGNO 9.15.4).
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C]

/-- The scalar obtained by tracing the Drinfeld isomorphism. -/
abbrev drinfeldDimension (X : C) : k := quantumDimension k (drinfeldIso X).hom

/-- An arbitrary exact pairing computes the trace. -/
theorem drinfeldDimension_closure {X Y : C} (q : ExactPairing X Y) :
    q.coevaluation' ≫ (β_ X Y).hom ≫ q.evaluation' = drinfeldDimension k X • 𝟙 _ :=
  (drinfeld_trace_pairing q).symm.trans (quantumDimension_asHom k _)

/-- The transported exact pairing computes the same scalar after a braided functor. -/
theorem drinfeldDimension_map {D : Type*} [Category* D] [FusionCategory k D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] [F.Linear k] (X : C) :
    drinfeldDimension k (F.obj X) = drinfeldDimension k X := by
  let Y := (Xᘁ : C)
  let p := mapExactPairing F X Y
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  apply smul_left_injective k (id_nonzero (𝟙_ D))
  change drinfeldDimension k (F.obj X) • 𝟙 (𝟙_ D) = drinfeldDimension k X • 𝟙 (𝟙_ D)
  rw [← drinfeldDimension_closure k p]
  change (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ≫ (β_ (F.obj X) (F.obj Y)).hom ≫
    μ F Y X ≫ F.map (ε_ X Y) ≫ η F = _
  have cl : η_ X Y ≫ (β_ X Y).hom ≫ ε_ X Y = drinfeldDimension k X • 𝟙 _ :=
    drinfeldDimension_closure k (inferInstance : ExactPairing X Y)
  simp only [Category.assoc, ← Functor.LaxBraided.braided_assoc, Functor.Monoidal.δ_μ_assoc,
    ← F.map_comp_assoc, cl, F.map_smul, F.map_id, Linear.comp_smul, Linear.smul_comp,
    Category.id_comp, Functor.Monoidal.ε_η]

/-- On a centralizing pair the Drinfeld map satisfies the tensor rule. -/
theorem drinfeldDimension_tensor_of_centralizes {X Y : C} (h : Centralizes X Y) :
    drinfeldDimension k (X ⊗ Y) = drinfeldDimension k X * drinfeldDimension k Y := by
  have e := drinfeldIso_tensor X Y
  rw [show (doubleBraiding X Y).hom = 𝟙 _ from h, Category.id_comp] at e
  exact (congrArg (quantumDimension k) e).trans (quantumDimension_tensor k _ _)

/-- A centralizing object of Drinfeld trace different from one cannot fix a simple. -/
theorem not_tensor_iso_of_drinfeldDimension [IsAlgClosed k] {X Y : C} [Simple Y] (h : Centralizes X Y)
    (d : drinfeldDimension k X ≠ 1) : ¬ Nonempty (X ⊗ Y ≅ Y) := by
  rintro ⟨e⟩
  have same := quantumDimension_conjugate k e _ _ (drinfeldIso_natural e.hom)
  have eq : drinfeldDimension k X * drinfeldDimension k Y = 1 * drinfeldDimension k Y :=
    (drinfeldDimension_tensor_of_centralizes k h).symm.trans (same.trans (one_mul _).symm)
  exact d (mul_right_cancel₀ (simple_quantumDimension_ne_zero k (drinfeldIso Y)) eq)

end CatLib.FusionCenter
