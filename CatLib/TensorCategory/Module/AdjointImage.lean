/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:42:14 +08:00
-/
module

public import CatLib.CategoryTheory.AdjunctionRetracts
public import CatLib.TensorCategory.Module.ModuleBaseChange
public import CatLib.TensorCategory.Module.SeparableAlgebra
public import CatLib.TensorCategory.ExactSequence.Central.MonoidalAlgebras

/-! # Modules over the right-adjoint image of an algebra

The transpose of the unit of the composite adjunction identifies free
modules by the projection formula.  For separable algebras, a tensor
functor whose image generates by retracts therefore induces an equivalence
of module categories through its lax monoidal right adjoint.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightModules

open AdjunctionRetracts CategoryTheory MonoidalCategory Functor.LaxMonoidal TensorFunctor Idempotents
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} [R.LaxMonoidal] (a : F ⊣ R)
    [a.IsMonoidal] (B : Mon D)

local notation "A" => Mon.X (R.mapMon.obj B)
local notation "S" => rightModuleMonad (A)
local notation "T" => rightModuleMonad B.X
local notation "H" => laxImage R B

/-- The module comparison on free objects has the projection formula as its carrier. -/
theorem freeComparison_f (X : C) :
    (freeComparison (H) (S).adj (a.comp (T).adj) X).f = projLeft a X B.X := by
  rw [freeComparison, Adjunction.homEquiv_counit, Monad.adj_counit]
  change ((a.comp (T).adj).unit.app X) ▷ R.obj B.X ≫ μ R _ B.X ≫ R.map ((T).μ.app _) = _
  erw [Adjunction.comp_unit_app, comp_whiskerRight, Category.assoc, μ_natural_left_assoc,
    ← R.map_comp]
  erw [Monad.adj_unit, (T).right_unit (F.obj X), R.map_id, Category.comp_id, MonoidalEM.left_eq]

variable [ProjectionFormula a]

include a in
theorem freeComparison_isIso (X : C) :
    IsIso (freeComparison (H) (S).adj (a.comp (T).adj) X) := by
  suffices IsIso ((S).forget.map (freeComparison (H) (S).adj (a.comp (T).adj) X)) from
    isIso_of_reflects_iso _ (S).forget
  change IsIso (freeComparison (H) (S).adj (a.comp (T).adj) X).f
  rw [freeComparison_f]
  infer_instance

omit [MonoidalCategory C] [F.Monoidal] [a.IsMonoidal] [ProjectionFormula a] in
/-- Free modules on image objects generate all modules up to retracts. -/
theorem exists_retract_free_image (dense : ∀ Y, ∃ X, Nonempty (Retract Y (F.obj X)))
    (sep : IsSeparableAlgebraObject B.X) (M : RightModules B.X) :
    ∃ X, Nonempty (Retract M ((T).free.obj (F.obj X))) := by
  obtain ⟨X, ⟨s⟩⟩ := dense M.A
  exact ⟨X, ⟨(sep.separation.freeRetract M).trans (s.map (T).free)⟩⟩

include a in
/-- For separable algebras the lax monoidal right adjoint induces an equivalence
between module categories whenever the image generates up to retracts. -/
theorem laxImage_isEquivalence [IsIdempotentComplete (RightModules B.X)]
    (dense : ∀ Y, ∃ X, Nonempty (Retract Y (F.obj X)))
    (src : IsSeparableAlgebraObject B.X) (tgt : IsSeparableAlgebraObject (A)) :
    (H).IsEquivalence := by
  let := freeComparison_isIso a B
  exact equivalenceOfFreeComparison (H) (S).adj (a.comp (T).adj)
    (exists_retract_free_image B dense src) (fun M => ⟨_, nonempty_freeRetract tgt M⟩)

end CatLib.RightModules
