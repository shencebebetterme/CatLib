/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:16:45 +08:00
-/
module

public import CatLib.TwoCategory.Local.Decomposition
public import CatLib.TwoCategory.Reconstruction

/-! # The component of the regular local module

An action orbit gives a nonzero arrow from the regular module exactly
when its base point is nonzero and transparent. This tests connectedness
and provides the generator needed for reconstruction at the regular object.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect.BraidedModCat
open CategoryTheory Bicategory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe v u w t
open Limits
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]

/-- The component of the regular module is detected by the existence
of an object with trivial holonomy. -/
theorem linked_iff (M : BraidedModCat.{u,u+1} k C) :
    Linked (regular k C) M ↔ ∃ m : M.base, M.transparent m ∧ ¬ IsZero m := by
  let E : (regular k C ⟶ M) ⥤ M.base.carrier :=
    (preserves (regular k C) M).ι ⋙ (ModCat.regularHom M.base).functor
  let : E.Faithful := ⟨fun {_ _ _ _} h => ObjectProperty.hom_ext _
    ((ModCat.regularHom M.base).functor.map_injective h)⟩
  let : E.Additive := ⟨by intros; rfl⟩
  constructor
  · rintro ⟨F,hF⟩
    refine ⟨_, M.transparent_eval F, fun h => hF ?_⟩
    rw [IsZero.iff_id_eq_zero]
    apply E.map_injective
    rw [E.map_id, E.map_zero]
    exact h.eq_of_src _ _
  · rintro ⟨m,hm,nz⟩
    refine ⟨M.orbit ⟨m,hm⟩, fun h => nz ?_⟩
    exact (E.map_isZero h).of_iso (λₗ[C] m).symm

/-- It suffices to test each simple module separately. -/
theorem connected_iff :
    Connected (BraidedModCat.{u,u+1} k C) ↔
      ∀ M : BraidedModCat.{u,u+1} k C, SimpleObject M →
        ∃ m : M.base, M.transparent m ∧ ¬ IsZero m := by
  let sr : SimpleObject (regular k C) := (simple_regular_iff k C).mpr (FusionCategory.simpleUnit k)
  exact ⟨fun h M s => (linked_iff M).mp (h _ _ sr s),
    fun h M N s t => Linked.trans k ((linked_iff M).mpr (h M s)).symm
      ((linked_iff N).mpr (h N t))⟩

/-- No global finiteness or splitting assumption is required to get a
generator when all simple modules admit a nonzero transparent object. -/
theorem regular_generates (h : Connected (BraidedModCat.{u,u+1} k C)) :
    Generates (regular k C) := by
  apply generates_of_simples finiteSums simpleDecompositions
  intro Y hy
  let sr : SimpleObject (regular k C) := (simple_regular_iff k C).mpr (FusionCategory.simpleUnit k)
  obtain ⟨F, hF⟩ := h _ _ sr hy
  let d := rightAdjointData F
  let := counit_isSplitEpi k d.2 hF
  exact ⟨⟨F, d.1, ⟨section_ d.2.counit, d.2.counit, IsSplitEpi.id _⟩⟩⟩

/-- In the connected case splittings suffice for reconstruction over
the regular loops. These loops were identified monoidally with the
Müger center by `regularLoops`. -/
def reconstruction (h : Connected (BraidedModCat.{u,u+1} k C))
    (split : IsCondensationComplete (ModCat.{u,u+1} k C)) :
    Biequivalence (BraidedModCat.{u,u+1} k C)
      (ModCat.{u+1,u+1} k (EndMonoidal (regular k C))) :=
  Comparison.reconstructionOfSplittings.{u+1,u+1,u+2,u} k (regular_generates h) (condensationComplete split)

end CatLib.TwoCategory.TwoVect.BraidedModCat
