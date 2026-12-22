/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:03:22 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Modules.Bilinear

/-! # Maps into two successive actions -/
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

variable [FiniteAbelianCategory k D] (P : Points W (s.op X))
  (Q : Points V (s.op P.obj))

theorem map_ext {f g : Y ⟶ T.obj P.obj}
    (h : ∀ w, f ≫ T.map (P.eval w) = g ≫ T.map (P.eval w)) : f = g := by
  let := s.additive
  let := s.linear
  let := s.lex
  let := FiniteLeftAdjoint.isRightAdjoint k (F)
  exact (P.map (F)).ext h

variable (f : V.V ⊗[k] W.V →ₗ[k] (Y ⟶ T.obj X))
    (r : ∀ h x, f ((tensor V W).ρ h x) = f x ≫ s.op X h)

include r in
theorem iterated :
    ∃! g : Y ⟶ Q.obj, ∀ v w, g ≫ Q.eval v ≫ T.map (P.eval w) ≫ T.μ.app X =
      f (v ⊗ₜ[k] w) := by
  let := s.additive
  let := s.linear
  let := s.lex
  let := FiniteLeftAdjoint.isRightAdjoint k (F)
  let q := P.map (F)
  let m (v : V.V) : Y ⟶ T.obj P.obj :=
    q.lift (s.liftTwo f v) (fun h w => s.prolong_inner f r v w h)
  have t (v : V.V) (w : W.V) : m v ≫ T.map (P.eval w) = s.prolong f v w :=
    q.lift_eval (s.liftTwo f v) _ w
  let b : V.V →ₗ[k] (Y ⟶ T.obj P.obj) := {
    toFun := m
    map_add' := fun u v => s.map_ext P fun w => by
      rw [add_comp,t,t,t]
      exact LinearMap.congr_fun (map_add (s.liftTwo f) u v) w
    map_smul' := fun c v => s.map_ext P fun w => by
      rw [Linear.smul_comp,t,t]
      exact LinearMap.congr_fun (map_smul (s.liftTwo f) c v) w }
  have e (h : H) (v : V.V) : b (V.ρ h v) = b v ≫ s.op _ h := by
    apply s.map_ext P
    intro w
    change m _ ≫ _ = (m _ ≫ _) ≫ _
    rw [assoc,← s.toFunctions.natural,← assoc,t,t,s.prolong_outer]
  refine ⟨Q.lift b e,fun v w => ?_,fun g hg => ?_⟩
  · rw [Q.lift_eval_assoc]
    change m v ≫ _ ≫ _ = _
    rw [← assoc,t,s.prolong_mul]
  · apply Q.ext
    intro v
    rw [Q.lift_eval]
    apply s.map_ext P
    intro w
    change _ = m v ≫ _
    rw [t]
    apply s.prolong_unique
    intro h
    rw [assoc,s.toFunctions.natural_assoc,assoc,← assoc (Q.eval v),← Q.comm]
    exact hg _ _

end Family
end SchemeAction
end CatLib