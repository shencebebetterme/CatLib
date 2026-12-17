/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Coherence
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.DiagramCenter
public import CatLib.FusionCategory.Finiteness.MoritaClasses

/-! # Endpoint exchange at rank two

The universal property of a crossed product extends coherent twisted
module actions. Its center obstructs any such extension in rank two.
The exceptional row of the mixed table and Schur's lemma supply the two
required coherence steps from an arbitrary fixed module class.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Diagram

open CategoryTheory MonoidalCategory MonoidalLeftAction SemisimpleModuleModel Actions
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

universe u
variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C]
    {F : C ⥤ C} [F.Monoidal] [F.IsEquivalence] [F.Linear ℂ] [F.Additive]

/-- The module universal property used of the crossed product by the order-two
action. Coherent twisted equivalences give linear actions on the same category,
restricting along the even inclusion and sending the odd generator to the
specified equivalence. There are no restrictions on the rank of the module. -/
structure Crossed (s : Involution F) (E : Type u) [Category.{0} E] [FusionCategory ℂ E] where
  even : C ⥤ E
  [monoidal : even.Monoidal]
  [linear : even.Linear ℂ]
  odd : E
  extend : ∀ (M : SemisimpleModuleModel.{u} ℂ C)
    (U : ModuleEquivalence C M.carrier (M.restrict F).carrier)
    (b : (s.square U).toModuleFunctor ≅ ModuleFunctor.id C M.carrier),
    (∀ m, b.hom.hom.app (U.toFunctor.obj m) = U.toFunctor.map (b.hom.hom.app m)) →
    ∃ (_ : MonoidalLeftAction E M.carrier) (_ : LinearModuleCategory E M.carrier ℂ),
      (∀ X, Nonempty (actionLeft M.carrier (even.obj X) ≅ actionLeft M.carrier X)) ∧
        Nonempty (actionLeft M.carrier odd ≅ (show M.carrier ⥤ M.carrier from U.toFunctor))

namespace Crossed
variable {E : Type u} [Category.{0} E] [FusionCategory ℂ E] {s : Involution F}
    (ext : Crossed s E) (H : HeckeRules C) (h : HeckeCenter C) (swap : H.Reverses F)
    (hE : ExtensionCenter E)
include ext H h swap

/-- A fixed module class of rank two would yield a rank-two indecomposable
module for the crossed product. Indecomposability follows from the original
action because all its translates are still available. -/
theorem extend_fixed (M : SemisimpleModuleModel.{u} ℂ C) (hm : H.Lifts M .r2)
    (U : ModuleEquivalence C M.carrier (M.restrict F).carrier) :
    ∃ N : SemisimpleModuleModel.{u} ℂ E, Nat.card (SimpleClass N.carrier) = 2 := by
  obtain ⟨b⟩ := Involution.identity H h hm (s.square U)
  obtain ⟨act, lin, ev, _⟩ := ext.extend M U b (s.coherent H swap hm U b)
  have irr : IsIndecomposableSemisimpleAction (C := E) (M := M.carrier) := by
    apply indecomposable_of_simple_quotients M.semisimple
    intro i j
    obtain ⟨X,p,hp⟩ := M.indecomposable.exists_translate_epi M.semisimple i j
    obtain ⟨e⟩ := ev X
    exact ⟨ext.even.obj X, e.hom.app i.rep ≫ p, inferInstance⟩
  refine ⟨⟨M.carrier, M.semisimple, M.nonzero, irr⟩, ?_⟩
  obtain ⟨f,_⟩ := hm
  exact (Nat.card_congr f.symm).trans (Nat.card_fin _)

include hE

/-- Theorem 7.2. Endpoint exchange has no fixed point on rank-two lifts. -/
theorem restrict_ne (x : ModuleClass C) (hx : H.actionRow x = .r2) : restrictPerm ℂ F x ≠ x := by
  induction x using Quotient.inductionOn with
  | _ M =>
    intro eq
    obtain ⟨U⟩ := (moduleClass_eq (M := M) (N := M.restrict F)).mp eq.symm
    obtain ⟨N,hN⟩ := ext.extend_fixed H h swap M ((H.actionRow_iff M _).mp hx) U
    exact hE.no_two N hN

/-- One lift suffices for the exact count of rank-two module categories. -/
theorem count (existsTwo : Model.r2.HasLift H.e) : Nat.card (H.Fiber .r2) = 2 := by
  let : Finite (ModuleClass C) := finite_classes ℂ C
  obtain ⟨x⟩ := (H.nonempty_fiber_iff _).mpr existsTwo
  let y : H.Fiber .r2 := H.exchangeFiber F swap .r2 x
  have ne : y ≠ x := fun eq => ext.restrict_ne H h swap hE x.1 x.2 (congrArg Subtype.val eq)
  let f : Bool → H.Fiber .r2 := fun b => cond b y x
  have inj : Function.Injective f := by
    intro i j hij
    cases i <;> cases j <;> simp [f, ne, ne.symm] at *
  exact le_antisymm (h.two_bound H) (by simpa using Nat.card_le_card_of_injective f inj)

/-- The two rank-two lifts are related by reversal and hence give the same
tensor-equivalence class of duals. -/
theorem exchange (x y : H.Fiber .r2) (ne : y ≠ x) :
    restrictPerm ℂ F x.val = y.val := by
  have card := ext.count H h swap hE ((H.nonempty_fiber_iff _).mp ⟨x⟩)
  have uniq := (Nat.card_eq_two_iff' x).mp card
  let z : H.Fiber .r2 := H.exchangeFiber F swap .r2 x
  have nz : z ≠ x := fun eq => ext.restrict_ne H h swap hE x.1 x.2 (congrArg Subtype.val eq)
  exact congrArg Subtype.val (uniq.unique nz ne)

theorem dual (x y : H.Fiber .r2) : dualClass ℂ C x.val = dualClass ℂ C y.val := by
  by_cases ne : y = x
  · rw [ne]
  rw [← ext.exchange H h swap hE x y ne]
  exact (dualClass_restrict ℂ C F x.val).symm

end Crossed
end CatLib.MoritaClassification.Diagram
