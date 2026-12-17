/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:46:03 +08:00
-/
module

public import CatLib.TwoCategory.Local.TwoVect.Holonomy
public import CatLib.TwoCategory.TwoVect.Module.Lineator

/-! # The global locality square

A local 1-cell preserves holonomy on the entire Deligne product. On a
pure tensor its global lineator contains the comparison between the
tensor of functors and the pointwise action of the two functors.
Naturality of the target holonomy cancels this comparison. Faithful
restriction proves that the resulting family of ordinary braided
functor squares suffices for the global 2-cell equation.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect.LocalModule
open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear InternalModule
open scoped Bicategory MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]
    {A : TwoVect.{u,u+1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
    (P Q : LocalModule A)
    (F : P.base.external ⟶ Q.base.external)

/-- The square on `A ⊠ M` compares the target and source holonomy via
the global module lineator. -/
def GlobalPreserves : Prop :=
  tensorHom (𝟙 A) (underlying F) ◁ Q.holonomy.val.hom ≫ (lineator F).hom =
    (lineator F).hom ≫ P.holonomy.val.hom ▷ underlying F

/-- The comparison `(𝟙 ⊠ F)(X ⊠ m) ≅ X ⊠ F(m)`. -/
def shift (X : A) (m : P.base.external) :=
  (tensorHomIso (𝟙 A) (underlying F)).app (X,m)

/-- The component formula for the global lineator, before canceling the
comparison on a pure input. -/
theorem lineator_app (X : A) (m : P.base.external) :
    (lineator F).hom.hom.app ((deligne A P.base.space).tensor.obj.obj (X,m)) =
      Q.base.act.obj.map (shift P Q F X m).hom ≫ μₗ F.obj.toFunctor X m := by
  have e := NatTrans.congr_app (lineator_restrict F) (X,m)
  refine e.trans ?_
  change 𝟙 _ ≫ Q.base.act.obj.map (shift P Q F X m).hom ≫ 𝟙 _ ≫ μₗ F.obj.toFunctor X m ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

theorem component_iff (X : A) (m : P.base.external) :
    let z := (deligne A P.base.space).tensor.obj.obj (X,m)
    Q.holonomy.val.hom.hom.app ((tensorHom (𝟙 A) (underlying F)).obj.obj z) ≫
        (lineator F).hom.hom.app z =
      (lineator F).hom.hom.app z ≫ F.obj.toFunctor.map (P.holonomy.val.hom.hom.app z) ↔
    Q.external.σ X (F.obj.toFunctor.obj m) ≫ μₗ F.obj.toFunctor X m =
      μₗ F.obj.toFunctor X m ≫ F.obj.toFunctor.map (P.external.σ X m) := by
  dsimp only
  erw [lineator_app, ← Category.assoc, ← Q.holonomy.val.hom.hom.naturality
    (shift P Q F X m).hom, Category.assoc, Category.assoc, cancel_epi]
  erw [external_σ, external_σ]
  rfl

/-- The global equation is equivalent to the ordinary braided-functor
condition (31) for every `X,m`. -/
theorem globalPreserves_iff :
    GlobalPreserves P Q F ↔ BraidedModCat.preserves P.external Q.external F := by
  constructor
  · intro h X m
    apply (component_iff P Q F X m).mp
    exact congrArg (fun t : (tensorHom (𝟙 A) (underlying F) ≫ Q.base.act) ⟶
        (P.base.act ≫ underlying F) =>
      t.hom.app ((deligne A P.base.space).tensor.obj.obj (X,m))) h
  · intro h
    apply (tensorHomEquivalence A P.base.space Q.base.space).fullyFaithfulFunctor.map_injective
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext p
    exact (component_iff P Q F p.1 p.2).mpr (h p.1 p.2)

/-- Every internal local functor thus has the global 2-cell equation. -/
theorem global_square (f : P ⟶ Q) : GlobalPreserves P Q f.obj :=
  (globalPreserves_iff P Q f.obj).mpr f.property

end CatLib.TwoCategory.TwoVect.LocalModule
