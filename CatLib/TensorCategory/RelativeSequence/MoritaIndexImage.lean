/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-20 00:16:59 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.KernelIndex
public import CatLib.TensorCategory.Module.DoubleRestriction

/-! # Existence of corresponding exact indecomposable modules -/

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

private def flipModule {C X Y : Type*} [Category* C] [Category* X] [Category* Y]
    [MonoidalCategory C] (s : MonoidalLeftAction C X) (t : MonoidalLeftAction C Y)
    (U : @ModuleEquivalence C X Y _ _ _ _ s t) : @ModuleEquivalence C Y X _ _ _ _ t s :=
  U.inverse

attribute [local instance] RightExactModuleFunctor.abelian
set_option maxHeartbeats 3800000
section
variable (P : KernelModule k A)
set_option quotPrecheck false
local notation "H" => RightExactModuleFunctor A R P.carrier k
local notation "F" => e.reverseEquivalence.functor

include ex in
/-- Exactness and indecomposability of the corresponding module follow
from the equivalence on endomorphism categories. -/
theorem image_exists :
    ∃ L : KernelModule k B, Sends (M := P.carrier) (L := L.carrier) e := by
  let d := reverseFiniteMultitensorOfExact k ex
  let : RigidCategory (D₀) := d.rigid
  let : Abelian (D₀) := d.abelian
  let : Linear k (D₀) := d.linear
  obtain ⟨fin,lin,et⟩ := moritaImage k ex P.exact
  obtain ⟨Q,_,_,a,_⟩ := DualModel.exists_evaluation P.exact
    (P.transitive.indecomposable k) P.nonzero
  let : FiniteTensorCategory k Qᴹᵒᵖ := FiniteTensorCategory.reverseTensor k Q
  let G := moritaHomEquivalence k R ex P.exact P.exact e.faithful
  let : G.functor.Monoidal := moritaHom_monoidal k R P.exact
  let : G.functor.Linear k := moritaHom_linear k R P.exact P.exact
  let : G.symm.functor.Monoidal := G.inverseMonoidal
  let : G.symm.functor.Linear k := CategoryTheory.Equivalence.inverseLinear k G
  let t := MoritaDualEquivalence.ofEndComparison G.symm (DualModel.witness a)
  obtain ⟨u⟩ := RestrictAction.round (M := H) e.reverseEquivalence
  let := e.reverseEquivalence.inverseMonoidal
  have z := flipModule (inferInstance : MonoidalLeftAction (D₀) (H))
    (letI := RestrictAction.action (F) (H); RestrictAction.action (r₀) (H)) u
  let := RestrictAction.action (F) (H)
  let := RestrictAction.linear (F) (M := H) k
  let v := t.restrictAlong (F)
  have ev := RestrictAction.exact (F) et
  let L : KernelModule k B := {
    carrier := H
    transitive := (v.indecomposable_of_finiteTensor ev).transitive k ev
    nonzero := v.exists_nonzero }
  exact ⟨L,⟨z⟩⟩

end

include ex in
/-- Every exact indecomposable target module is represented, and any
exact preimage provided by Morita theory is indecomposable. -/
theorem preimage_exists (L : KernelModule k B) :
    ∃ P : KernelModule k A, Sends (M := P.carrier) (L := L.carrier) e := by
  obtain ⟨Q,_,_,b,_⟩ := DualModel.exists_evaluation L.exact
    (L.transitive.indecomposable k) L.nonzero
  let : FiniteTensorCategory k Qᴹᵒᵖ := FiniteTensorCategory.reverseTensor k Q
  let d := reverseFiniteMultitensorOfExact k ex
  let : RigidCategory (D₀) := d.rigid
  let : Abelian (D₀) := d.abelian
  let : Linear k (D₀) := d.linear
  let := e.reverseEquivalence.inverseMonoidal
  let : (r₀).Additive := Functor.additive_of_preserves_binary_products _
  let := RestrictAction.action (r₀) L.carrier
  let lin := RestrictAction.linear (M := L.carrier) (r₀) k
  obtain ⟨N,_,_,_,_,_,_,en,⟨T⟩⟩ := moritaEssentiallySurjective k ex e.faithful L.carrier lin
    (RestrictAction.exact (r₀) L.exact)
  have h : Sends (M := N) (L := L.carrier) e := ⟨T⟩
  let a := common_witness e ex e.exists_nonzero en h (DualModel.witness b)
  let P : KernelModule k A := {
    carrier := N
    transitive := (a.indecomposable_of_finiteTensor en).transitive k en
    nonzero := a.exists_nonzero }
  exact ⟨P,h⟩

end CatLib.RelativeSequence.KernelModule
