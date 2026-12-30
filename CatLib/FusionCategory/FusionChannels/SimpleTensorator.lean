/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:10:12 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.TensorComparison
public import CatLib.CategoryTheory.Semisimple.LinearLabels
public import CatLib.FusionCategory.Grothendieck.FusionRing
public import CatLib.CategoryTheory.Monoidal.UnitComparison
public import CatLib.CategoryTheory.Monoidal.ComparisonNaturality

/-! # Extending prescribed tensor comparisons on simple representatives -/

@[expose] public section
noncomputable section
namespace CatLib.ChannelComparison
open CategoryTheory MonoidalCategory MonoidalPreadditive
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

universe v
variable {k : Type v} {I : Type*} [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [FusionCategory k C]
    [Category* D] [FusionCategory k D]
    {V : I → C} {W : I → D}

/-- An enumeration by actual simple objects, including the isomorphisms
to the representatives used in the semisimple extension lemmas. -/
structure Labels {C : Type*} [Category* C] [Abelian C] (V : I → C) where
  index : I ≃ SimpleClass C
  iso (i : I) : V i ≅ (index i).rep

namespace Labels
variable (v : Labels V) (w : Labels W)

/-- Match prescribed simple objects in two split semisimple categories. -/
theorem equivalence_of_semisimple {A B : Type*}
    [Category* A] [Abelian A] [Linear k A] [LocallyFinite k A]
    [Category* B] [Abelian B] [Linear k B] [LocallyFinite k B]
    {U : I → A} {Z : I → B} (v : Labels U) (w : Labels Z) [Small.{v} I]
    (ss : ∀ X : A, IsFiniteSemisimple X) (tt : ∀ X : B, IsFiniteSemisimple X) :
    ∃ E : A ≌ B, E.functor.Linear k ∧ Nonempty (∀ i, Z i ≅ E.functor.obj (U i)) := by
  let s := split_of_isAlgClosed A k
  let t := split_of_isAlgClosed B k
  obtain ⟨E,l,⟨m⟩⟩ := SimpleClass.linear_of_numberings v.index w.index s t ss tt
  exact ⟨E,l,⟨fun i => w.iso i ≪≫ m i ≪≫ E.functor.mapIso (v.iso i).symm⟩⟩

include v w in
theorem equivalence [Small.{v} I] :
    ∃ E : C ≌ D, E.functor.Linear k ∧ Nonempty (∀ i, W i ≅ E.functor.obj (V i)) := by
  exact equivalence_of_semisimple v w (IsMultifusionCategory.semisimple (k:=k))
    (IsMultifusionCategory.semisimple (k:=k))

variable (F : C ⥤ D) [F.Additive] [F.Linear k]

include v in
theorem extend (u : ∀ i j, F.obj (V i) ⊗ F.obj (V j) ≅ F.obj (V i ⊗ V j)) :
    ∃ η : curriedTensorPre F ≅ curriedTensorPost F,
      ∀ i j, (η.hom.app (V i)).app (V j) = (u i j).hom := by
  have p (x y : SimpleClass C) : ∃ a : F.obj x.rep ⊗ F.obj y.rep ≅ F.obj (x.rep ⊗ y.rep),
      ∀ i j (h : v.index i = x) (l : v.index j = y),
        let f := v.iso i ≪≫ eqToIso (congrArg SimpleClass.rep h)
        let g := v.iso j ≪≫ eqToIso (congrArg SimpleClass.rep l)
        (F.map f.hom ⊗ₘ F.map g.hom) ≫ a.hom = (u i j).hom ≫ F.map (f.hom ⊗ₘ g.hom) := by
    obtain ⟨i,rfl⟩ := v.index.surjective x
    obtain ⟨j,rfl⟩ := v.index.surjective y
    refine ⟨(F.mapIso (v.iso i) ⊗ᵢ F.mapIso (v.iso j)).symm ≪≫ u i j ≪≫
      F.mapIso (v.iso i ⊗ᵢ v.iso j), ?_⟩
    intro a b h l
    obtain rfl := v.index.injective h
    obtain rfl := v.index.injective l
    simp [← F.map_comp]
  choose a ha using p
  let s := split_of_isAlgClosed C k
  let ss := IsMultifusionCategory.semisimple (C := C) (k := k)
  let η := Semisimple.tensorComparison k F s ss a
  refine ⟨η,fun i j => ?_⟩
  have b (x y : SimpleClass C) : (η.hom.app x.rep).app y.rep = (a x y).hom := by
    unfold η Semisimple.tensorComparison
    let (X : C) : ((curriedTensorPre F).obj X).Additive := inferInstanceAs (F ⋙ tensorLeft (F.obj X)).Additive
    let (X : C) : ((curriedTensorPost F).obj X).Additive := inferInstanceAs ((tensorLeft X) ⋙ F).Additive
    let (X : C) : ((curriedTensorPre F).obj X).Linear k := inferInstanceAs ((F ⋙ tensorLeft (F.obj X)).Linear k)
    let (X : C) : ((curriedTensorPost F).obj X).Linear k := inferInstanceAs (((tensorLeft X) ⋙ F).Linear k)
    apply Semisimple.bilinearIso_hom_app
  apply (cancel_mono (F.map ((v.iso i).hom ⊗ₘ (v.iso j).hom))).mp
  refine (TensorComparison.natural F η (v.iso i).hom (v.iso j).hom).symm.trans ?_
  change _ ≫ (η.hom.app _).app _ = _
  rw [b]
  simpa using ha _ _ i j rfl rfl

end Labels

end CatLib.ChannelComparison
