/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:51:06 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Coregular
public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.FusionLimit

/-! # The universal properties of multiplication and the identity section -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace SchemeAction
open Bimonad.Induced Functor.OplaxMonoidal
variable {k : Type u} [Field k] {D : Type*} [Category* D] [TensorCategory k D]
  (T : Monad D) [IsBimonad T]
local notation "K" => T.obj (𝟙_ D)
local notation "U" => 𝟙_ D
local notation "F" => T.toFunctor
open scoped TensorProduct
variable {H : Type u} [Ring H] [HopfAlgebra k H]
namespace Functions
variable {T} (b : Functions k H T)
open Bimonad

/-- Maps into the twice transformed object are families of maps into the
once transformed object, with one free coordinate. -/
def Coinduced : Prop := ∀ (X Y : D) (a : H →ₗ[k] (Y ⟶ T.obj X)),
  ∃! f : Y ⟶ T.obj (T.obj X), ∀ h, f ≫ b.op _ h ≫ T.μ.app X = a h

def UnitFiber : Prop := ∀ (X Y : D) (f : Y ⟶ T.obj X),
  (∀ h, f ≫ b.op _ h = Coalgebra.counit (R := k) h • f) →
    ∃! g : Y ⟶ X, g ≫ T.η.app X = f

theorem fusion_eval (h : H) (X : D) :
    (T.map (λ_ (T.obj X)).inv ≫ leftFusion T (𝟙_ D) X) ≫
      b.trace T h ▷ T.obj X ≫ (λ_ _).hom = b.op (T.obj X) h ≫ T.μ.app X := by
  rw [← b.eval_left h,leftFusion,left,l,assoc,assoc,whisker_exchange_assoc,
    leftUnitor_naturality,assoc,assoc,assoc]

theorem coinduced (t : IsSumOfTensorUnits (T.obj (𝟙_ D)))
    (s : Function.Bijective (b.trace T)) (hopf : LeftFusionInvertible T) : b.Coinduced := by
  intro X Y a
  let e := LinearEquiv.ofBijective (b.trace T) s
  let d := T.map (λ_ (T.obj X)).inv ≫ leftFusion T (𝟙_ D) X
  have := hopf (𝟙_ D) X
  have : IsIso d := by unfold d; infer_instance
  obtain ⟨g,u,r⟩ := coregular t (a.comp e.symm.toLinearMap)
  refine ⟨g ≫ inv d,fun h => ?_,fun f q => ?_⟩
  · rw [← b.fusion_eval,← assoc]
    change ((g ≫ inv d) ≫ d) ≫ _ = _
    rw [assoc,assoc,IsIso.inv_hom_id_assoc]
    exact (u (e h)).trans (congrArg a (e.symm_apply_apply h))
  · apply (cancel_mono d).mp
    rw [assoc,IsIso.inv_hom_id,comp_id]
    apply r
    intro p
    obtain ⟨h,rfl⟩ := e.surjective p
    rw [assoc]
    exact (congrArg (f ≫ ·) (b.fusion_eval h X)).trans
      ((q h).trans (congrArg a (e.symm_apply_apply h)).symm)

theorem double_ext (c : b.Coinduced) {X Y : D} {f g : Y ⟶ T.obj (T.obj X)}
    (h : ∀ p, f ≫ b.op _ p ≫ T.μ.app X = g ≫ b.op _ p ≫ T.μ.app X) : f = g := by
  let a := (Linear.leftComp k (T.obj X) g).comp
    ((Linear.rightComp k (T.obj (T.obj X)) (T.μ.app X)).comp (b.op (T.obj X)))
  exact (c X Y a).unique h (fun _ => rfl)

theorem unitFiber (c : b.Coinduced) (s : UnitLimit T) : b.UnitFiber := by
  intro X Y f h
  have e : f ≫ T.η.app (T.obj X) = f ≫ T.map (T.η.app X) := by
    apply b.double_ext c
    intro p
    erw [assoc,assoc,b.identity_assoc,b.natural_assoc,T.right_unit,comp_id,h,
      Linear.smul_comp,T.left_unit,Linear.comp_smul,comp_id]
  obtain ⟨g,r⟩ := Fork.IsLimit.lift' (s X).some f e
  refine ⟨g,r,fun v hv => ?_⟩
  exact Fork.IsLimit.hom_ext (s X).some (hv.trans r.symm)

end Functions
end SchemeAction
end CatLib