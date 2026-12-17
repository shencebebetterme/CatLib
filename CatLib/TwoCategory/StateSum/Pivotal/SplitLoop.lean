/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:14:37 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.SplitTrace
public import CatLib.TwoCategory.StateSum.Pivotal.WeakLoop
public import CatLib.CategoryTheory.Semisimple.SchurGenerators
public import CatLib.TensorCategory.Basic

/-! # Spherical descent through a split cap

A fully faithful linear tensor functor identifies the endomorphisms of
the identity loop with the ground field. Bending transports this property
to the evaluation strand. A splitting at the target of evaluation then
suffices to detect the two loop traces.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] {X D I : B} {P : Planar B}
    {R L : B ⥤ᵖ B} {p : L.obj D = R.obj X} {e : R.obj X ⟶ I}
    (t : LoopTurn P R L X D p e) (c : Compatible P) (sR : Preserves P R)
    (sL : Preserves P L) (k : Type*) [Field k] [∀ X Y : B, Preadditive (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)]

/-- A fully faithful linear tensor embedding identifies the endomorphisms
of the identity 1-cell with scalars, over any ground field. -/
theorem loop_unit_scalars {C : Type*} [Category* C] [TensorCategory k C]
    (F : C ⥤ EndMonoidal X) [F.Monoidal] [F.Full] [F.Faithful] [F.Linear k] :
    Function.Bijective (algebraMap k (End (𝟙 X))) :=
  bijective_algebraMap_end_of_iso (Functor.Monoidal.εIso F).symm
    ((bijective_algebraMap_end_map_iff k F (.ofFullyFaithful F) (𝟙_ C)).mpr
      (IsTensorCategory.unit_scalars (k := k)))

namespace LoopTurn
variable [LocallyLinear k B]
    [(cap R X rfl e).Full] [(cap R X rfl e).Faithful] [(cap R X rfl e).Linear k]
    (split : ∀ {w : I ⟶ I} (v : w ⟶ 𝟙 I), v ≠ 0 → ∃ s, s ≫ v = 𝟙 _)

include t c sR sL split in
/-- Fully faithful linear bending and splitting onto the target identity
give equality of loop traces at an object with scalar identity endomorphisms. -/
theorem loop_trace_of_split (scalar : Function.Bijective (algebraMap k (End (𝟙 X))))
    {f : X ⟶ X} (u : f ⟶ f) : (P.dual f).left u = (P.dual f).right u := by
  let H := cap R X rfl e
  have h := (bijective_algebraMap_end_map_iff k H (.ofFullyFaithful H) (𝟙 X)).mpr scalar
  have nz : 𝟙 (H.obj (𝟙 X)) ≠ 0 := fun z =>
    one_ne_zero (α := k) (h.injective (by rw [map_one, map_zero]; exact End.ext z))
  have hs (v : H.obj (𝟙 X) ⟶ H.obj (𝟙 X)) : ∃ r : k, v = r • 𝟙 _ := by
    obtain ⟨r,hr⟩ := h.surjective (End.of v)
    exact ⟨r,congrArg End.asHom hr.symm⟩
  apply H.map_injective
  exact c.right_injective_of_split k _ nz hs split (t.cut c sR sL u)

include t c sR sL split in
/-- The restriction is spherical without local semisimplicity or simplicity
of every identity. Only the stated splitting at the tensor unit is needed. -/
theorem restrict_spherical_of_split {C : Type*} [Category* C] [TensorCategory k C]
    (F : C ⥤ EndMonoidal X) [F.Monoidal] [F.Full] [F.Faithful] [F.Linear k] :
    (c.restrict F).IsTraceSpherical := by
  let := P.hasAdjoints
  let := endRigid X
  have h : (c.loopPivotal X).IsTraceSpherical :=
    c.loopPivotal_trace_iff.mpr (fun _ u =>
      t.loop_trace_of_split c sR sL k split (loop_unit_scalars k F) u)
  exact h.restrict F

end LoopTurn
end CatLib.TwoCategory.StateSum
