/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:51:30 +08:00
-/
module

public import CatLib.TensorCategory.Module.SeparableFunctor
public import CatLib.TensorCategory.Module.AlgebraTensor
public import Mathlib.CategoryTheory.Monoidal.CommMon_

/-! # Reflection of separability and étaleness by tensor embeddings

The section of multiplication lifts through full faithfulness after
composition with the tensor comparison. Faithfulness detects its two
bimodule equations and the equation splitting multiplication.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory MonObj
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- A fully faithful strong monoidal functor reflects separability. -/
theorem IsSeparableAlgebraObject.of_map (F : C ⥤ D) [F.Monoidal]
    (ff : F.FullyFaithful) {A : C} [MonObj A]
    (h : IsSeparableAlgebraObject (F.obj A)) : IsSeparableAlgebraObject A := by
  open Functor.LaxMonoidal in
    obtain ⟨s,hs,sec⟩ := h
    let t := ff.preimage (s ≫ Functor.LaxMonoidal.μ F A A)
    have eq : F.map t = s ≫ Functor.LaxMonoidal.μ F A A := ff.map_preimage _
    have mul : Functor.LaxMonoidal.μ F A A ≫ F.map μ[A] = μ[F.obj A] := rfl
    refine ⟨t, ⟨?_, ?_⟩, ?_⟩
    · apply ff.map_injective
      apply (cancel_epi (Functor.LaxMonoidal.μ F A A)).mp
      rw [F.map_comp, F.map_comp, F.map_comp, ← μ_natural_right_assoc, eq,
        ← Category.assoc, mul, ← Category.assoc, hs.1, whiskerLeft_comp]
      simp only [Category.assoc, Functor.LaxMonoidal.associativity_inv_assoc,
        ← μ_natural_left, ← comp_whiskerRight_assoc, mul]
    · apply ff.map_injective
      apply (cancel_epi (Functor.LaxMonoidal.μ F A A)).mp
      rw [F.map_comp, F.map_comp, F.map_comp, ← μ_natural_left_assoc, eq,
        ← Category.assoc, mul, ← Category.assoc, hs.2, comp_whiskerRight]
      simp only [Category.assoc, Functor.LaxMonoidal.associativity_assoc,
        ← μ_natural_right, ← whiskerLeft_comp_assoc, mul]
    · apply ff.map_injective
      rw [F.map_comp, eq, Category.assoc, mul, sec, F.map_id]

/-- A fully faithful braided tensor functor reflects étaleness. -/
theorem IsEtaleAlgebraObject.of_map [BraidedCategory C] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] (ff : F.FullyFaithful) {A : C} [MonObj A]
    (h : IsEtaleAlgebraObject (F.obj A)) : IsEtaleAlgebraObject A := by
  refine ⟨⟨?_⟩, h.2.of_map F ff⟩
  apply ff.map_injective
  apply (cancel_epi (Functor.LaxMonoidal.μ F A A)).mp
  rw [F.map_comp, Functor.LaxBraided.braided_assoc]
  exact h.1.mul_comm

end CatLib
