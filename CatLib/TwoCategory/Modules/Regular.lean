/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:16:02 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Adjoints
public import CatLib.TwoCategory.Semisimple
public import CatLib.TensorCategory.Module.MoritaSecondDual

/-! # The regular object of the bicategory of modules

Evaluation at the tensor unit identifies module functors out of the
regular module with the target category. The endomorphism category of
the regular module recovers the original tensor category. The order
comes from diagrammatic composition in `Bicategory`, so right tensoring
by `X` followed by right tensoring by `Y` corresponds to `X ⊗ Y`.

See EGNO §§7.2, 7.12 on regular modules and dual categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.ModCat
open CategoryTheory MonoidalCategory
universe v u w
variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [MultifusionCategory k C]

/-- The regular module is `C` with its left tensor action `X ⊙ₗ Y = X ⊗ Y`. -/
def regular : ModCat.{v,u} k C := by
  letI := regularLinearModuleCategory (C := C) k
  exact of k C C (IsMultifusionCategory.semisimple k)

variable {k C}

/-- A module functor from the regular object is determined by its value
at `𝟙_ C`. The inverse sends `m` to the orbit functor `X ↦ X ⊙ₗ m`. -/
def regularHom (M : ModCat.{v,u} k C) : (regular k C ⟶ M) ≌ M.carrier :=
  RightExactModuleFunctor.regularEquivalence k C M

@[simp] theorem regularHom_obj (M : ModCat.{v,u} k C) (F : regular k C ⟶ M) :
    (regularHom M).functor.obj F = F.obj.toFunctor.obj (𝟙_ C) := rfl

instance (M : ModCat.{v,u} k C) : (regularHom M).functor.Additive where
  map_add := by intros; rfl

instance (M : ModCat.{v,u} k C) : (regularHom M).functor.Linear k where
  map_smul := by intros; rfl

variable (k C)

/-- The linear tensor equivalence `C ≌ EndMonoidal (regular k C)` sends
`X` to right tensoring by `X`. -/
def regularEnd : C ≌ EndMonoidal (regular k C) :=
  (ModuleFunctor.regularExactAction k C).asEquivalence

instance regularEnd_monoidal : (regularEnd k C).functor.Monoidal :=
  inferInstanceAs (ModuleFunctor.regularExactAction k C).Monoidal

instance regularEnd_additive : (regularEnd k C).functor.Additive :=
  Functor.additive_of_preserves_binary_products _

instance regularEnd_linear : (regularEnd k C).functor.Linear k where
  map_smul f r := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    exact (tensorLeft (show C from m)).map_smul r f

@[simp] theorem regularEnd_obj (X m : C) :
    ((regularEnd k C).functor.obj X).obj.toFunctor.obj m = m ⊗ X := rfl

@[simp] theorem regularEnd_map {X Y : C} (f : X ⟶ Y) (m : C) :
    ((regularEnd k C).functor.map f).hom.hom.app m = m ◁ f := rfl

/-- Evaluation takes the identity 1-cell to `𝟙_ C`. Consequently the
regular object is simple precisely when the tensor unit is simple. -/
theorem simple_regular_iff : SimpleObject (regular k C) ↔ Simple (𝟙_ C) := by
  let F := (regularHom (regular k C)).functor
  constructor
  · intro h
    exact simple_obj F (𝟙 (regular k C))
  · intro h
    let : Simple (F.obj (𝟙 (regular k C))) := h
    exact F.simple_of_simple_obj _

end CatLib.TwoCategory.ModCat
