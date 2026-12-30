/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:51:30 +08:00
-/
module

public import CatLib.TensorCategory.Module.ProjectedSection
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
  let := ff.faithful
  obtain ⟨s, hs, sec⟩ := h
  exact separable_of_projected_section F A rfl s hs sec
    (ff.preimage (s ≫ Functor.LaxMonoidal.μ F A A)) (ff.map_preimage _)

namespace IsSeparableAlgebraObject

theorem of_monIso {B B' : Mon C}
    (e : B ≅ B') (h : IsSeparableAlgebraObject B.X) :
    IsSeparableAlgebraObject B'.X := by
  let i : B.X ≅ B'.X := (Mon.forget C).mapIso e
  let : IsMonHom i.hom := e.hom.isMonHom_hom
  exact h.of_iso i

theorem monIso_iff {B B' : Mon C} (e : B ≅ B') :
    IsSeparableAlgebraObject B.X ↔ IsSeparableAlgebraObject B'.X :=
  ⟨of_monIso e, of_monIso e.symm⟩

theorem mapMon_iff (F : C ⥤ D) [F.Monoidal] (ff : F.FullyFaithful) (B : Mon C) :
    IsSeparableAlgebraObject (F.mapMon.obj B).X ↔ IsSeparableAlgebraObject B.X :=
  ⟨of_map F ff, map F B.X⟩

theorem mapComp_iff {E : Type*} [Category* E] [MonoidalCategory E]
    (F : C ⥤ D) (G : D ⥤ E) [F.LaxMonoidal] [G.LaxMonoidal] (B : Mon C) :
    IsSeparableAlgebraObject ((F ⋙ G).mapMon.obj B).X ↔
      IsSeparableAlgebraObject (G.mapMon.obj (F.mapMon.obj B)).X :=
  monIso_iff (Functor.mapMonCompIso.app B)

end IsSeparableAlgebraObject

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
