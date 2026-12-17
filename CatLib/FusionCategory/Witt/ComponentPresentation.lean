/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:11:20 +08:00
-/
module

public import CatLib.FusionCategory.ModuleComponent
public import CatLib.FusionCategory.AlgebraModuleAction
public import CatLib.FusionCategory.Equivalence
public import CatLib.TensorCategory.Module.ModuleEquivalence
public import CatLib.TensorCategory.Module.TensorFunctorReconstruction

/-! # Algebra presentations of individual module components

For every orbit of simple objects in a finite semisimple `C`-module
category `M`, reconstruction on that orbit gives a fully faithful
module functor `C_A ⥤ M` with nonzero indecomposable semisimple source.
See EGNO, *Tensor Categories*, §§7.6 and 7.10.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

section
variable {C M N : Type*} [Category* C] [Category* M] [Category* N]
  [MonoidalCategory C] [Abelian M] [Abelian N] [MonoidalLeftAction C M]
  [MonoidalLeftAction C N] (E : ModuleEquivalence C M N)

include E in
/-- Indecomposability transfers across a module equivalence.
Translate epimorphisms `X ⊙ i ↠ j` using the lineator of the equivalence. -/
theorem ModuleEquivalence.indecomposable_of_equivalence
    (ss : ∀ n : N, IsFiniteSemisimple n)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := N)) :
    IsIndecomposableSemisimpleAction (C := C) (M := M) := by
  let F := E.toFunctor
  let : F.asEquivalence.functor.Additive := Functor.additive_of_preserves_binary_products _
  apply indecomposable_of_simple_quotients (isFiniteSemisimple_of_equivalence F.asEquivalence ss)
  intro i j
  let := simple_obj F i.rep
  let := simple_obj F j.rep
  let a := SimpleClass.repOfIso (F.obj i.rep)
  let b := SimpleClass.repOfIso (F.obj j.rep)
  obtain ⟨X,p,hp⟩ := irr.exists_translate_epi ss (SimpleClass.of (F.obj i.rep))
    (SimpleClass.of (F.obj j.rep))
  let f : F.obj (X ⊙ₗ i.rep) ⟶ F.obj j.rep :=
    Functor.OplaxLeftLinear.δₗ F X i.rep ≫ (actionLeft N X).map a.inv ≫ p ≫ b.hom
  have : Epi f := by unfold f; infer_instance
  exact ⟨X, F.preimage f, F.epi_of_epi_map (by rw [F.map_preimage]; infer_instance)⟩
end

universe v u w
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FusionCategory k C]
  {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
  [MonoidalLeftAction C M] [LinearModuleCategory C M k]

/-- A simple `s` determines a presentation of its component by all right
modules over an algebra, embedded fully faithfully in the ambient category.
The image consists precisely of objects supported on the orbit of `s`. -/
theorem simpleActionOrbit.exists_algebraEmbedding (ss : ∀ m : M, IsFiniteSemisimple m)
    (s : SimpleClass M) :
    ∃ (A : Mon C) (F : ModuleFunctor C (RightModules A.X) M),
      F.toFunctor.Full ∧ F.toFunctor.Faithful ∧
      Nonempty (SimpleClass (RightModules A.X)) ∧
      (∀ m : RightModules A.X, IsFiniteSemisimple m) ∧
      IsIndecomposableSemisimpleAction (C := C) (M := RightModules A.X) ∧
      ∀ m, F.toFunctor.essImage m ↔ simpleSupport (simpleActionOrbit C s) m := by
  let S := simpleActionOrbit C s
  let p := simpleSupport S
  let (i : SimpleClass M) : Projective i.rep := projective_of_semisimple ss _
  let := simpleActionOrbit.action (C := C) ss s
  let := simpleActionOrbit.linearModuleCategory (V := C) k ss s
  let := simpleSupport.finiteAbelian S k ss
  let i := Classical.choice (simpleActionOrbit.nonempty_simples (C := C) s)
  let sem := simpleSupport.semisimple S ss
  let irr := simpleActionOrbit.indecomposable (C := C) ss s
  obtain ⟨A,⟨E⟩⟩ := ModuleInternalHom.exists_moduleEquivalence (C := C) k sem
  let incl := fullSubcategoryModuleInclusion p ((simpleActionOrbit.stable (C := C) ss s).action_closed ss)
  let F := E.inverse.toModuleFunctor.comp incl
  have same : F.toFunctor = E.inverse.toFunctor ⋙ p.ι := rfl
  let := simple_obj E.toFunctor i.rep
  let e := E.inverse.toFunctor.asEquivalence
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  refine ⟨A,F,by rw [same]; infer_instance,by rw [same]; infer_instance,
    ⟨SimpleClass.of (E.toFunctor.obj i.rep)⟩, isFiniteSemisimple_of_equivalence e sem,
    E.inverse.indecomposable_of_equivalence sem irr, ?_⟩
  intro m
  constructor
  · rintro ⟨a,⟨e⟩⟩
    exact p.prop_of_iso e (E.inverse.toFunctor.obj a).property
  · intro hm
    let y : p.FullSubcategory := ⟨m,hm⟩
    exact ⟨E.inverse.toFunctor.objPreimage y,⟨p.ι.mapIso (E.inverse.toFunctor.objObjPreimageIso y)⟩⟩

end CatLib
