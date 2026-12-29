/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:26:24 +08:00
-/
module

public import CatLib.TensorCategory.Center.PositiveAction

/-! # A positive right action is determined by the underlying left module -/

@[expose] public section
noncomputable section
namespace CatLib.PositiveAction
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open MonoidallyIsomorphic FusionCenter DualModuleCategory BraidedAutEquivClass
open Functor.LaxMonoidal
set_option maxHeartbeats 1700000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u v
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [FiniteTensorCategory k C]
    [BraidedCategory C]
    {M N : Type*} [Category.{v} M] [Category.{v} N] [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    [MonoidalLeftAction C N] [LinearModuleCategory C N k] [FiniteAbelianCategory k N]
    (e : MoritaDualEquivalence (C := C) (D := C) k M)
    (d : MoritaDualEquivalence (C := C) (D := C) k N)
attribute [local instance] actionLeft_preservesFiniteColimits ActionEnd.additiveRight
local notation "R" => e.equiv.functor
local notation "S" => d.equiv.functor
local notation "J" => centerAction C M k
local notation "L" => centerAction C N k
local notation "U" => Center.forget (DualModuleCategory C M k)
local notation "V" => Center.forget (DualModuleCategory C N k)
local notation "P" => Center.ofBraided C
local notation "O" => CenterOpposite.functor C
local notation "W" => sectionRight C
local notation "H" => (e.selected.equiv.functor ⋙ O) ⋙ Center.forget Cᴹᵒᵖ

omit [IsAlgClosed k] [FiniteAbelianCategory k M] [FiniteAbelianCategory k N] in
theorem compare_right
    (p : of e.selected ∈ trivialOn k (P)) (q : of d.selected ∈ trivialOn k (P))
    (T : ModuleEquivalence C M N) [T.toFunctor.Linear k] :
    MonoidallyIsomorphic (S) ((R) ⋙ (T.dualEquivalence k).functor) := by
  let B := (T.dualEquivalence k).functor
  apply CentralEnd.Inner.cancel_left _ _ (W)
  have a : MonoidallyIsomorphic (positiveInduction k C N) (positiveInduction k C M ⋙ B) :=
    ((ModuleFunctor.conjugate_action T k).whiskerLeft (P)).trans (assoc _ _ _).symm
  exact ((positive_iff d).mp q).symm.trans <| a.trans <|
    (((positive_iff e).mp p).whiskerRight B).trans (assoc _ _ _)

/-- On the positive locus, left module equivalence already implies
bimodule equivalence. -/
theorem bimodule_of_left (ex : IsExactModuleAction C M) (ey : IsExactModuleAction C N)
    (p : of e.selected ∈ trivialOn k (P)) (q : of d.selected ∈ trivialOn k (P))
    (T : ModuleEquivalence C M N) :
    letI := e.rightAction
    letI := e.bimoduleCategory
    letI := d.rightAction
    letI := d.bimoduleCategory
    Nonempty (BimoduleCategoryEquivalence C C M N) := by
  let : T.toFunctor.Linear k := ModuleFunctor.linearOfAction k T.toModuleFunctor
  have t := compare_right e d p q T
  have h : MonoidallyIsomorphic ((J) ⋙ U) ((H) ⋙ R) :=
    (e.selected_comparison.whiskerRight _).trans <| (assoc _ _ _).trans <|
      ((induction_forget (R)).whiskerLeft _).trans (assoc _ _ _).symm
  have g : MonoidallyIsomorphic ((L) ⋙ V) ((H) ⋙ S) :=
    (ModuleFunctor.conjugate_action T k).trans <|
      (h.whiskerRight _).trans <| (assoc _ _ _).trans (t.symm.whiskerLeft _)
  exact CentralEnd.equivalent_of_common_action e d (H) ex ey
    (e.indecomposable_of_finiteTensor ex) (d.indecomposable_of_finiteTensor ey) h g

end CatLib.PositiveAction
