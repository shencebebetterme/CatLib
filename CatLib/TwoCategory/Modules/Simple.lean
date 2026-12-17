/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:11:43 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Semisimple
public import CatLib.FusionCategory.DualUnit
public import CatLib.FusionCategory.ModuleSupport
public import CatLib.FusionCategory.Grothendieck.FusionRules

/-! # Simple objects in the bicategory of modules

A nontrivial stable simple support gives a nonscalar endomorphism of the
identity module functor. Conversely, indecomposability and Schur's lemma
force each endomorphism to be scalar.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory MonoidalCategory MonoidalOpposite
set_option backward.isDefEq.respectTransparency false
universe u t

section Simple
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {C : Type t}
    [Category.{u} C] [MultifusionCategory k C]
    (M : ModCat.{u,u+1} k C)

/-- The identity module functor is simple exactly when the category is
nonzero and the action admits no nontrivial stable simple support. -/
theorem ModCat.simple_iff_indecomposable :
    SimpleObject M ↔ Nonempty (SimpleClass M) ∧
      IsIndecomposableSemisimpleAction (C := C) (M := M.carrier) := by
  constructor
  · intro s
    let := LocallyFiniteSemisimple.finite (k := k) M M
    constructor
    · by_contra empty
      apply id_nonzero (𝟙 M)
      exact ModCat.cell_ext fun i => (empty ⟨i⟩).elim
    · apply indecomposable_of_dualUnitScalars M.semisimple k
      intro f
      let t : End (𝟙 M) := .of f.asHom.unmop
      obtain ⟨r, hr⟩ := (split_of_isAlgClosed (M ⟶ M) k (𝟙 M)).2 t
      refine ⟨r, End.ext ?_⟩
      apply Quiver.Hom.unmop_inj
      exact congrArg End.asHom hr
  · rintro ⟨ne, irr⟩
    apply (LocallyFiniteSemisimple.semisimple (k := k) (𝟙 M)).simple_of_scalar_end k
    constructor
    · intro a b h
      let i := Classical.choice ne
      exact smul_left_injective k (id_nonzero i.rep)
        (congrArg (fun f : End (𝟙 M) => f.asHom.hom.hom.app i.rep) h)
    · intro f
      obtain ⟨r, hr, _⟩ := ModuleFunctor.id_end_scalar k irr M.semisimple f.asHom.hom
      refine ⟨r, End.ext ?_⟩
      apply ModCat.cell_ext
      intro i
      exact (hr i.rep).symm

end Simple

end CatLib.TwoCategory
