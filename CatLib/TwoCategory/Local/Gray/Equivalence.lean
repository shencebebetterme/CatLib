/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:08:52 +08:00
-/
module

public import CatLib.TwoCategory.Local.Gray.Adjunction

/-! # Equivalences of local modules

An equivalence between the underlying modules lifts exactly when
its forward map preserves the chosen holonomies. The lifted inverse,
unit and counit agree with the original data. This is the reflection
of equivalences of Décoppet–Xu, Remark 2.2.2
(https://arxiv.org/abs/2307.02843).
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

namespace Algebra.LocalModule
variable {A : B} {S : Algebra G A} {b : Braiding G} {k : S.Braided b}
    (M N : LocalModule k)

/-- Lift a right-module equivalence using the adjoint compatibility criterion. -/
def liftEquivalence (e : Bicategory.Equivalence M.base N.base) (h : maps M N e.hom) :
    Bicategory.Equivalence M N where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, (Module.compatible_adjunction e.adj M.holonomy N.holonomy).mp h⟩
  unit := ObjectProperty.isoMk _ e.unit
  counit := ObjectProperty.isoMk _ e.counit
  left_triangle := Iso.ext (ObjectProperty.hom_ext _ e.left_triangle_hom)

/-- Forget locality, retaining the complete adjoint equivalence. -/
def underlying (e : Bicategory.Equivalence M N) : Bicategory.Equivalence M.base N.base where
  hom := e.hom.obj
  inv := e.inv.obj
  unit := ((forget k).mapFunctor M M).mapIso e.unit
  counit := ((forget k).mapFunctor N N).mapIso e.counit
  left_triangle := Iso.ext (congrArg (fun u => ((forget k).mapFunctor M N).map u) e.left_triangle_hom)

/-- Local adjoint equivalences correspond exactly to adjoint equivalences
of right modules with local forward map. -/
def equivalenceEquiv :
    Bicategory.Equivalence M N ≃
      {e : Bicategory.Equivalence M.base N.base // maps M N e.hom} where
  toFun e := ⟨underlying M N e, e.hom.property⟩
  invFun e := liftEquivalence M N e.val e.property
  left_inv _ := rfl
  right_inv _ := rfl

/-- The strict forgetful functor reflects equivalences of 1-cells. -/
theorem isEquivalence_iff (f : M ⟶ N) :
    (∃ e : Bicategory.Equivalence M N, e.hom = f) ↔
      ∃ e : Bicategory.Equivalence M.base N.base, e.hom = f.obj := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨underlying M N e, rfl⟩
  · rintro ⟨e, h⟩
    have a : maps M N e.hom := h.symm ▸ f.property
    refine ⟨liftEquivalence M N e a, ?_⟩
    cases f
    dsimp only at h
    cases h
    rfl

end Algebra.LocalModule
end CatLib.TwoCategory.Gray
