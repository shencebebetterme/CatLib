/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:56:41 +08:00
-/
module

public import CatLib.TwoCategory.Local.Descent
public import CatLib.TwoCategory.Local.TwoVect.Comparison

/-! # Lifting splittings to braided module categories

For each local 2-condensation monad, any splitting of its underlying
monad lifts with the same target module category, functors and
structural cells. This includes nonunital special Frobenius monads.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect.BraidedModCat
open CategoryTheory Bicategory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe v u w t
variable {k : Type w} [Field k] {C : Type t} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
  {M : BraidedModCat.{v,u} k C} {N : ModCat.{v,u} k C}

section Lift
variable (c : Condensation M.base N) (h : preserves M M (c.f ≫ c.g))

/-- The natural retraction on the underlying functors. -/
def underlyingRetract :
    Retract (𝟭 N.carrier) (c.g.obj.toFunctor ⋙ c.f.obj.toFunctor) where
  i := c.retraction.i.hom.hom
  r := c.retraction.r.hom.hom
  retract := congrArg (fun f => f.hom.hom) c.retraction.retract

/-- The holonomy on the target is determined by the original
holonomy and the retraction. -/
def descended (h : preserves M M (c.f ≫ c.g)) : BraidedModCat.{v,u} k C :=
  ⟨N, ActionIso.descend (underlyingRetract c) M.braiding.val h,
    ActionIso.descend_laws (underlyingRetract c) M.braiding.val h M.braiding.property⟩

theorem preserves_return : preserves (descended c h) M c.g :=
  fun X n => (ActionIso.component_map (underlyingRetract c) M.braiding.val h X n).symm

theorem preserves_forward : preserves M (descended c h) c.f := by
  let := ActionIso.return_faithful (underlyingRetract c)
  exact preserves_cancel (preserves_return c h) h

/-- The original section and projection are already local 2-cells. -/
def liftCondensation : Condensation M (descended c h) where
  f := ⟨c.f, preserves_forward c h⟩
  g := ⟨c.g, preserves_return c h⟩
  retraction := {
    i := ObjectProperty.homMk c.retraction.i
    r := ObjectProperty.homMk c.retraction.r
    retract := ObjectProperty.hom_ext _ c.retraction.retract }

end Lift

variable {E : M ⟶ M} (m : CondensationMonad E)

/-- Forget the holonomy on an actual special Frobenius monad. -/
def underlyingMonad : CondensationMonad E.obj where
  mul := m.mul.hom
  comul := m.comul.hom
  assoc := congrArg (fun f => f.hom) m.assoc
  left_linear := congrArg (fun f => f.hom) m.left_linear
  right_linear := congrArg (fun f => f.hom) m.right_linear
  special := congrArg (fun f => f.hom) m.special

/-- Create a splitting, including the two compatibility diagrams. -/
def liftSplitting (q : (underlyingMonad m).Splitting) : m.Splitting :=
  let h : preserves M M (q.condensation.f ≫ q.condensation.g) :=
    preserves_of_iso q.iso E.property
  { target := descended q.condensation h
    condensation := liftCondensation q.condensation h
    iso := ObjectProperty.isoMk _ q.iso
    mul := ObjectProperty.hom_ext _ q.mul
    comul := ObjectProperty.hom_ext _ q.comul }

/-- Condensation completeness of ordinary modules implies condensation
completeness of local modules over the same category. -/
theorem condensationComplete (complete : IsCondensationComplete (ModCat.{v,u} k C)) :
    IsCondensationComplete (BraidedModCat.{v,u} k C) := by
  intro M E m
  exact (complete (underlyingMonad m)).map (liftSplitting m)

end CatLib.TwoCategory.TwoVect.BraidedModCat
