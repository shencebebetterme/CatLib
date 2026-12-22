/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:32:46 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Modules.Independent
public import CatLib.TensorCategory.SchemeAction.Modules.Evaluation

/-! # Restriction of the exterior action to the diagonal -/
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
  {T : Monad D} [IsBimonad T]
local notation "K" => T.obj (𝟙_ D)
local notation "U" => 𝟙_ D
local notation "F" => T.toFunctor
open scoped TensorProduct
variable {H : Type u} [Ring H] [HopfAlgebra k H]
variable {V W : FiniteModuleRep k H} (s : Family k H T)
namespace Family
open FiniteModuleRep Preadditive
variable {X Y : D}

variable {Z : D}

include s in
theorem delta_mono (X Y : D) : Mono (δ (F) X Y) where
  right_cancellation {Z} f g eq := by
    have e (h : H) : (f ≫ δ (F) X Y) ≫ s.op X h ▷ T.obj Y =
        (f ≫ δ (F) X Y) ≫ T.obj X ◁ s.op Y h := by
      rw [assoc,assoc,← s.tensor₁,← s.tensor₂]
    exact (s.diagonal X Y Z _ e).unique rfl eq.symm

variable (f : V.V →ₗ[k] (Z ⟶ T.obj X ⊗ T.obj Y))

theorem diagonal_lift
    (p : ∀ h v, f (V.ρ h v) = f v ≫ s.op X h ▷ T.obj Y)
    (q : ∀ h v, f (V.ρ h v) = f v ≫ T.obj X ◁ s.op Y h) :
    ∃! g : Z ⟶ s.act V (X ⊗ Y), ∀ v, g ≫ s.ev V (X ⊗ Y) v ≫ δ (F) X Y = f v := by
  let := s.delta_mono X Y
  have e (v : V.V) := s.diagonal X Y Z (f v) fun h => (p h v).symm.trans (q h v)
  let m : V.V →ₗ[k] (Z ⟶ T.obj (X ⊗ Y)) := {
    toFun v := (e v).choose
    map_add' a b := (cancel_mono (δ (F) X Y)).mp (by
      rw [add_comp,(e a).choose_spec.1,(e b).choose_spec.1,(e _).choose_spec.1,map_add])
    map_smul' r v := (cancel_mono (δ (F) X Y)).mp (by
      rw [Linear.smul_comp,(e v).choose_spec.1,(e _).choose_spec.1,map_smul];rfl) }
  have d (v : V.V) : m v ≫ δ (F) X Y = f v := (e v).choose_spec.1
  have h (r : H) (v : V.V) : m (V.ρ r v) = m v ≫ s.op _ r := by
    rw [← cancel_mono (δ (F) X Y),assoc,s.tensor₁,← assoc,d,d,p]
  let P := s.space V (X ⊗ Y)
  refine ⟨P.lift m h,fun v => ?_,fun g hg => ?_⟩
  · exact (P.lift_eval_assoc m h v _).trans (d v)
  · apply P.ext
    intro v
    rw [P.lift_eval,← cancel_mono (δ (F) X Y),assoc,d]
    exact hg v

def onDiagonal (V : FiniteModuleRep k H) (X Y : D) :
    letI := s.comm
    Points (alongDiagonal V) (independent (s.op X) (s.op Y)) := by
  let := s.comm
  refine {
    obj := s.act V (X ⊗ Y)
    eval := (Linear.rightComp k _ (δ (F) X Y)).comp (s.ev V (X ⊗ Y))
    comm := ?_
    universal := ?_ }
  · intro t v
    induction t with
    | add a b p q => rw [map_add,LinearMap.add_apply,map_add,p,q,map_add,comp_add]
    | tmul h g =>
      change s.ev V _ (V.ρ (h * g) v) ≫ δ (F) X Y =
        (s.ev V _ v ≫ δ (F) X Y) ≫ (s.op X h ⊗ₘ s.op Y g)
      rw [s.ev_comm_assoc,s.mul,assoc,s.tensor₂,← assoc (s.op _ h),s.tensor₁,
        assoc,assoc,MonoidalCategory.tensorHom_def]
  · intro Z f hf
    apply s.diagonal_lift (V := V) (X := X) (Y := Y) f
    · intro h v
      have t := hf (h ⊗ₜ[k] (1 : H)) v
      rw [alongDiagonal_tmul,mul_one,independent_apply,s.one,tensorHom_id] at t
      exact t
    · intro h v
      have t := hf ((1 : H) ⊗ₜ[k] h) v
      rw [alongDiagonal_tmul,one_mul,independent_apply,s.one,id_tensorHom] at t
      exact t

end Family
end SchemeAction
end CatLib