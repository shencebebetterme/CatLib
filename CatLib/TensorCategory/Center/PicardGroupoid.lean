/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:25:47 +08:00
-/
module

public import CatLib.TensorCategory.Center.PicardClasses
public import CatLib.TensorCategory.Module.Conjugation
public import Mathlib.CategoryTheory.Groupoid

/-! # The groupoid of invertible modules

An arrow remembers a module equivalence up to module natural isomorphism.
Its connected component remembers only the module equivalence class.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u v
variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [FiniteTensorCategory k C]
    [BraidedCategory C]
    {M N P : PicardModule k C}

/-- Equivalence of arrows uses the full module functor, including its lineator. -/
def arrowSetoid (M N : PicardModule k C) :
    Setoid (ModuleEquivalence C M.carrier N.carrier) :=
  Setoid.comap ModuleEquivalence.toModuleFunctor (isIsomorphicSetoid _)

/-- Composition on representatives descends by whiskering in both variables. -/
def compose (f : Quotient (arrowSetoid M N)) (g : Quotient (arrowSetoid N P)) :
    Quotient (arrowSetoid M P) :=
  Quotient.liftOn₂ f g (fun S T => Quotient.mk _ (S.trans T)) (by
    rintro S T S' T' ⟨a⟩ ⟨b⟩
    exact Quotient.sound ⟨(ModuleFunctor.postcompose T.toModuleFunctor M.carrier).mapIso a ≪≫
      (ModuleFunctor.precompose S'.toModuleFunctor P.carrier).mapIso b⟩)

/-- The category of classes of module equivalences, before introducing inversion. -/
@[instance_reducible] def arrowCategory (k : Type*) [Field k] (C : Type u) [Category.{v} C]
    [FiniteTensorCategory k C] [BraidedCategory C] : Category (PicardModule k C) where
  Hom M N := Quotient (arrowSetoid M N)
  id M := Quotient.mk _ (ModuleEquivalence.refl C M.carrier)
  comp := compose
  id_comp f := Quotient.inductionOn f fun S =>
    Quotient.sound ⟨ModuleFunctor.idComp S.toModuleFunctor⟩
  comp_id f := Quotient.inductionOn f fun S =>
    Quotient.sound ⟨ModuleFunctor.compId S.toModuleFunctor⟩
  assoc f g h := Quotient.inductionOn₃ f g h fun S T U =>
    Quotient.sound ⟨ModuleFunctor.compAssoc S.toModuleFunctor T.toModuleFunctor U.toModuleFunctor⟩

/-- Composition is composition of module equivalences. Their units and
counits identify both composites with the corresponding identity. -/
instance groupoid : Groupoid (PicardModule k C) := by
  letI := arrowCategory k C
  apply Groupoid.ofIsIso
  intro M N f
  refine Quotient.inductionOn f fun S => ?_
  exact ⟨⟨Quotient.mk _ S.inverse, Quotient.sound ⟨S.unitIso.symm⟩,
    Quotient.sound ⟨S.counitIso⟩⟩⟩

/-- The arrow represented by a module equivalence. -/
def ofEquivalence (T : ModuleEquivalence C M.carrier N.carrier) : M ⟶ N :=
  Quotient.mk (arrowSetoid M N) T

theorem ofEquivalence_eq_iff (S T : ModuleEquivalence C M.carrier N.carrier) :
    ofEquivalence S = ofEquivalence T ↔ Nonempty (S.toModuleFunctor ≅ T.toModuleFunctor) :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

@[simp] theorem ofEquivalence_refl (M : PicardModule k C) :
    ofEquivalence (ModuleEquivalence.refl C M.carrier) = 𝟙 M := rfl

@[simp] theorem ofEquivalence_trans (S : ModuleEquivalence C M.carrier N.carrier)
    (T : ModuleEquivalence C N.carrier P.carrier) :
    ofEquivalence (S.trans T) = ofEquivalence S ≫ ofEquivalence T := rfl

@[simp] theorem ofEquivalence_inverse (S : ModuleEquivalence C M.carrier N.carrier) :
    ofEquivalence S.inverse = inv (ofEquivalence S) :=
  IsIso.eq_inv_of_hom_inv_id (Quotient.sound ⟨S.unitIso.symm⟩)

theorem ofEquivalence_surjective :
    Function.Surjective (ofEquivalence (M := M) (N := N)) :=
  fun f => Quotient.inductionOn f fun S => ⟨S,rfl⟩

/-- The connected components of the groupoid recover the Picard classes. -/
theorem nonempty_hom_iff (M N : PicardModule k C) :
    Nonempty (M ⟶ N) ↔ Quotient.mk (equivalence k C) M = Quotient.mk _ N := by
  constructor
  · rintro ⟨f⟩
    obtain ⟨S,_⟩ := ofEquivalence_surjective f
    exact Quotient.sound ⟨S⟩
  · intro h
    obtain ⟨S⟩ := Quotient.exact h
    exact ⟨ofEquivalence S⟩

end CatLib.PicardModule
