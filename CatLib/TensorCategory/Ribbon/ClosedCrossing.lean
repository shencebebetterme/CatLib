/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:35:11 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.ScalarTrace
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
import CatLib.CategoryTheory.Monoidal.Duality.MonoidalFamily

/-! # A closed crossing and the ribbon dimension

For any dual pair the trace of the identity is obtained by multiplying
the untwisted closed crossing by the simple twist scalar. No positivity
or assumption on the characteristic of the field is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false

section
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [BraidedCategory C] [BraidedCategory D]

/-- The closed crossing for a chosen right dual pair. -/
def crossingClosure (X Y : C) [ExactPairing X Y] : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X Y ≫ (β_ X Y).hom ≫ ε_ X Y

/-- The value of the closed crossing depends only on the isomorphism class of
the first object. The two right duals and pairings may be chosen independently. -/
theorem crossingClosure_congr {X X' Y Y' : C} [ExactPairing X Y] [ExactPairing X' Y']
    (i : X ≅ X') : crossingClosure X Y = crossingClosure X' Y' := by
  rw [crossingClosure, crossingClosure,
    ← ExactPairing.coevaluation_comp_rightMateIso (B := Y) i, Category.assoc,
    BraidedCategory.braiding_naturality_assoc, ExactPairing.rightMateIso_comp_evaluation]

/-- A strong braided tensor functor sends a closed crossing to the corresponding
closed crossing for the transported pairing. -/
theorem crossingClosure_map (F : C ⥤ D) [F.Braided] (X Y : C) [ExactPairing X Y] :
    letI := mapExactPairing F X Y
    crossingClosure (F.obj X) (F.obj Y) = ε F ≫ F.map (crossingClosure X Y) ≫ η F := by
  change (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ≫
    (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X ≫ F.map (ε_ X Y) ≫ η F = _
  rw [← Functor.LaxBraided.braided_assoc]
  simp only [crossingClosure, Category.assoc, Functor.Monoidal.δ_μ_assoc, Functor.map_comp]

end

namespace FusionCenter
variable {k : Type*} [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [MonoidalPreadditive C]
    [IsFusionCategory k C] (r : RibbonStructure C)

/-- The ribbon dimension at a simple scalar twist is `θ_X` times the closed crossing.
This also holds for a pairing different from the chosen rigid structure. -/
theorem scalar_twist_closure (X Y : C) [p : ExactPairing X Y] {a : k}
    (e : r.θ.hom.app X = a • 𝟙 X) :
    a • crossingClosure X Y = ribbonTrace k r X (𝟙 X) • 𝟙 (𝟙_ C) := by
  have eq := (TensorCategory.unitEndEquiv C k).apply_symm_apply (r.trace (𝟙 X))
  change algebraMap k (End (𝟙_ C)) (ribbonTrace k r X (𝟙 X)) = r.trace (𝟙 X) at eq
  rw [Algebra.algebraMap_eq_smul_one] at eq
  have h := (congrArg End.asHom eq).trans (r.trace_eq_closure_of_pairing p (𝟙 X))
  rw [e, Category.id_comp, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
    Category.id_comp, Linear.comp_smul] at h
  exact h.symm

/-- When the twist on an object is already known to be scalar, comparing
the corresponding twisted closure is equivalent to checking its dimension.
No simplicity assumption on the object is needed. -/
theorem scalar_twist_closure_iff (X Y : C) [p : ExactPairing X Y] {a d : k}
    (e : r.θ.hom.app X = a • 𝟙 X) :
    a • crossingClosure X Y = d • 𝟙 (𝟙_ C) ↔ ribbonTrace k r X (𝟙 X) = d := by
  rw [scalar_twist_closure r X Y e]
  exact ⟨fun h => (TensorCategory.unitEndEquiv C k).injective (End.ext h),
    fun h => congrArg (fun x : k => x • 𝟙 (𝟙_ C)) h⟩

end FusionCenter
end CatLib
