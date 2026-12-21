/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-20 00:17:30 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.KernelIndex

/-! # Reflection of equivalences in the Morita correspondence -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.KernelModule
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
open scoped MonoidalRightAction
open Functor.LeftLinear Functor.LaxLeftLinear

open RelativeSequence Functor.OplaxLeftLinear Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {k : Type v} [Field k] [IsAlgClosed k] {A B R : Type v}
    [Category.{v} A] [Category.{v} B] [Category.{v} R]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B]
    [Abelian R] [Linear k R] [FiniteAbelianCategory k R]
    [MonoidalLeftAction A R] [LinearModuleCategory A R k]
    (e : MoritaDualEquivalence (C := A) (D := B) k R)
    (ex : IsExactModuleAction A R)

local notation "D₀" => (DualModuleCategory A R k)ᴹᵒᵖ
local notation "r₀" => e.reverseEquivalence.inverse

open DualModel
attribute [local instance] RightExactModuleFunctor.abelian
set_option maxHeartbeats 3800000

variable {P P' : KernelModule k A} {L L' : KernelModule k B}

omit [FiniteAbelianCategory k R] [IsAlgClosed k] [LinearModuleCategory A R k] in
/-- Change the representative of the target module class. -/
theorem sends_of_class (h : Sends (M := P.carrier) (L := L.carrier) e)
    (p : L.classOf = L'.classOf) : Sends (M := P.carrier) (L := L'.carrier) e := by
  obtain ⟨G⟩ := (L.class_eq L').mp p
  let := e.reverseEquivalence.inverseMonoidal
  let := RestrictAction.action (r₀) L.carrier
  let := RestrictAction.action (r₀) L'.carrier
  let U : ModuleEquivalence (D₀) L.carrier L'.carrier :=
    {toModuleFunctor := RestrictAction.restrict (r₀) G.toModuleFunctor,
     isEquivalence := G.isEquivalence}
  obtain ⟨T⟩ := h
  exact ⟨U.inverse.trans T⟩

include ex in
/-- The correspondence preserves and reflects equivalence classes.
Reflection uses the local equivalence on *all* module functors. -/
theorem class_iff (h : Sends (M := P.carrier) (L := L.carrier) e)
    (g : Sends (M := P'.carrier) (L := L'.carrier) e) :
    P.classOf = P'.classOf ↔ L.classOf = L'.classOf := by
  let := e.reverseEquivalence.inverseMonoidal
  let := RestrictAction.action (r₀) L.carrier
  let := RestrictAction.action (r₀) L'.carrier
  obtain ⟨T⟩ := h
  obtain ⟨U⟩ := g
  rw [class_eq,class_eq]
  constructor
  · rintro ⟨G⟩
    let : G.toFunctor.Linear k := ModuleFunctor.linearOfAction k G.toModuleFunctor
    let F : RightExactModuleFunctor A P.carrier P'.carrier k :=
      ⟨G.toModuleFunctor,ModuleFunctor.equiv_rightExactLinear k G⟩
    let : F.obj.toFunctor.IsEquivalence := G.isEquivalence
    let V : ModuleEquivalence (D₀) (RightExactModuleFunctor A R P.carrier k)
        (RightExactModuleFunctor A R P'.carrier k) :=
      {toModuleFunctor := ((moritaHom k R P.exact P'.exact).obj F).obj
       isEquivalence := RightExactModuleFunctor.postcompose_isEquivalence R F}
    let W := (T.trans V).trans U.inverse
    exact ⟨{toModuleFunctor := RestrictAction.extend (r₀) W.toModuleFunctor
            isEquivalence := W.isEquivalence}⟩
  · rintro ⟨G⟩
    let V : ModuleEquivalence (D₀) L.carrier L'.carrier :=
      {toModuleFunctor := RestrictAction.restrict (r₀) G.toModuleFunctor,
       isEquivalence := G.isEquivalence}
    exact ⟨reflectModuleEquivalence k ex P.exact P'.exact e.faithful
      ((T.inverse.trans V).trans U)⟩

end CatLib.RelativeSequence.KernelModule
