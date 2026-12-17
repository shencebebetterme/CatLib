/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:41:50 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Algebra.Operations
public import CatLib.TwoCategory.TwoVect.Modules
public import CatLib.TwoCategory.TwoVect.Bimodule.Regular
public import CatLib.TensorCategory.Module.DualExactAction

/-! # The free internal module on the unit of 2Vect

For every algebra A the regular left module is free on Vect. Restriction
along the algebra unit gives an equivalence of hom categories. It is
compatible with postcomposition since it is given by whiskering.
No choice of duals is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect.Algebra
open CategoryTheory MonoidalCategory Bicategory
set_option backward.isDefEq.respectTransparency false

section
variable (k : Type*) [Field k] (C N : Type*) [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k]

/-- Evaluate a functor on the unit even when the source action is
presented by a structure propositionally equal to regular multiplication. -/
def atUnit (t : MonoidalLeftAction C C) :
    letI := t
    RightExactModuleFunctor C C N k ⥤ N :=
  letI := t
  { obj := fun F => F.obj.toFunctor.obj (𝟙_ C)
    map := fun η => η.hom.hom.app (𝟙_ C)
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

theorem atUnit_isEquivalence (t : MonoidalLeftAction C C) (h : t = selfLeftAction C) :
    (atUnit k C N t).IsEquivalence := by
  subst t
  exact inferInstanceAs (RightExactModuleFunctor.regularEquivalence k C N).functor.IsEquivalence
end

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {A : TwoVect.{u,u+1} k}
  (R : Algebra A) (P : R.LeftModules)

/-- Restrict a module 1-cell with regular source along the unit `Vect ⟶ A`. -/
def restrictUnit :
    letI := R.monoidal
    (R.regularLeft ⟶ P) ⥤ (vect k ⟶ P.space) :=
  letI := R.monoidal
  ModCat.forget R.regularLeft.external P.external ⋙ precomp P.space R.unit

/-- Restriction on objects is literally composition with the unit 1-cell. -/
theorem restrictUnit_obj :
    letI := R.monoidal
    ∀ F : R.regularLeft ⟶ P, (R.restrictUnit P).obj F =
      R.unit ≫ (ModCat.forget R.regularLeft.external P.external).obj F :=
  letI := R.monoidal
  fun _ => rfl

/-- The regular module represents the functor of linear maps from Vect. -/
def freeOnVect :
    letI := R.monoidal
    (R.regularLeft ⟶ P) ≌ (vect k ⟶ P.space) := by
  letI := R.monoidal
  let h : (R.restrictUnit P ⋙ (lineEquivalence P.space).functor).IsEquivalence :=
    atUnit_isEquivalence k A.carrier P.external.carrier _ R.regularLeft_action
  let := Functor.isEquivalence_of_comp_right (R.restrictUnit P) (lineEquivalence P.space).functor
  exact (R.restrictUnit P).asEquivalence

/-- The restriction square for postcomposition by a module 1-cell.
Its comparison is the associator of the three underlying linear functors. -/
def restrictUnit_postcomp (Q : R.LeftModules) :
    letI := R.monoidal
    ∀ G : P ⟶ Q,
      postcomp R.regularLeft G ⋙ R.restrictUnit Q ≅
        R.restrictUnit P ⋙ postcomp (vect k) ((ModCat.forget P.external Q.external).obj G) := by
  letI := R.monoidal
  intro G
  exact NatIso.ofComponents (fun F =>
    (α_ R.unit ((ModCat.forget R.regularLeft.external P.external).obj F)
      ((ModCat.forget P.external Q.external).obj G)).symm)
    (fun {F H} η => by
      apply ObjectProperty.hom_ext
      apply NatTrans.ext
      funext V
      change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
      rw [Category.comp_id, Category.id_comp]
      rfl)

/-- Extension and its isomorphism on the line, with the lineator of
the extension supplied by the module hom category. -/
def extendFromVect :
    letI := R.monoidal
    ∀ t : vect k ⟶ P.space, Σ F : R.regularLeft ⟶ P, (R.restrictUnit P).obj F ≅ t :=
  letI := R.monoidal
  fun t => ⟨(R.freeOnVect P).inverse.obj t, (R.freeOnVect P).counitIso.app t⟩

end CatLib.TwoCategory.TwoVect.Algebra
