/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:42:51 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.SimpleTwist
public import CatLib.FusionCategory.Grothendieck.FusionDuality
import CatLib.CategoryTheory.Monoidal.TensorDefectComposition
import CatLib.TensorCategory.TwistScalar

/-! # Duality for a balancing with specified scalar components

Scalar action on the chosen simple representatives is enough. Neither
algebraic closure nor a simple tensor unit is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidingTwist
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
    [IsMultifusionCategory k C] [BraidedCategory C]

/-- A balancing with scalar simple components is ribbon if and only if its
scalars agree on dual labels. -/
theorem isRibbon_iff_scalars (r : BraidingTwist C) (τ : SimpleClass C → kˣ)
    (h : ∀ i, r.θ.hom.app i.rep = (τ i : k) • 𝟙 i.rep) :
    r.IsRibbon ↔ ∀ i, τ (fusionDualClass k i) = τ i := by
  have eq (i : SimpleClass C) : rightAdjointMate (r.θ.hom.app i.rep) =
      r.θ.hom.app (i.repᘁ : C) ↔ τ (fusionDualClass k i) = τ i := by
    let : Simple (i.repᘁ) := simple_rightDual k i.rep
    have dual : r.θ.hom.app (i.repᘁ : C) =
        (τ (fusionDualClass k i) : k) • 𝟙 (i.repᘁ : C) :=
      scalar_app_of_iso (e := Iso.refl (𝟭 C)) (f := r.θ) (a := τ (fusionDualClass k i))
        (h _) (fusionDualClassRepIso k i).symm
    erw [h, TensorCategory.rightAdjointMate_smul_id k (τ i : k) i.rep, dual,
      (smul_left_injective k (id_nonzero (i.repᘁ))).eq_iff, Units.val_inj, eq_comm]
  exact ⟨fun w i => (eq i).mp (w _), fun w =>
    DualCompatible.of_simple (IsMultifusionCategory.semisimple (k := k))
      fun i => (eq i).mpr (w i)⟩

end CatLib.BraidingTwist
