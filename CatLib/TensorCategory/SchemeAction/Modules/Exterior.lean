/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:32:02 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Modules.Independent

/-! # External tensor product of represented families -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
variable {k : Type u} [Field k] {D : Type*} [Category* D] [TensorCategory k D]
  {H : Type u} [Ring H] [Algebra k H]

namespace SchemeAction
open FiniteModuleRep Preadditive
variable {V W : FiniteModuleRep k H} {X Y Z : D} {a : H →ₗ[k] (X ⟶ X)} {b : H →ₗ[k] (Y ⟶ Y)}

namespace Points

variable (f : V.V ⊗[k] W.V →ₗ[k] (Z ⟶ X ⊗ Y))
    (hf : ∀ t z, f (V.tensorAction W t z) = f z ≫ independent a b t)

include hf in
theorem first (hb : b 1 = 𝟙 _) (h : H) (v : V.V) (w : W.V) :
    f (V.ρ h v ⊗ₜ[k] w) = f (v ⊗ₜ[k] w) ≫ a h ▷ Y := by
  have e := hf (h ⊗ₜ[k] (1 : H)) (v ⊗ₜ[k] w)
  rw [tensorAction_tmul,TensorProduct.map_tmul,map_one,Module.End.one_apply,
    independent_apply,hb,tensorHom_id] at e
  exact e

variable (P : Points V a) (Q : Points W b)

theorem lift_external (ha : a 1 = 𝟙 _) (hb : b 1 = 𝟙 _)
    (t : ∀ u z, f (V.tensorAction W u z) = f z ≫ independent a b u) :
    ∃! g : Z ⟶ P.obj ⊗ Q.obj, ∀ z, g ≫ independent P.eval Q.eval z = f z := by
  let := (tensorLeftAdjunction X Xᘁ).isRightAdjoint
  let := (tensorRightAdjunction (ᘁQ.obj) Q.obj).isRightAdjoint
  let L := Q.map (tensorLeft X)
  let R := P.map (tensorRight Q.obj)
  let c := TensorProduct.curry f
  have r (v : V.V) (h : H) (w : W.V) :
      c v (W.ρ h w) = c v w ≫ X ◁ b h := by
    have e := t ((1 : H) ⊗ₜ[k] h) (v ⊗ₜ[k] w)
    rw [tensorAction_tmul,TensorProduct.map_tmul,map_one,Module.End.one_apply,
      independent_apply,ha,id_tensorHom] at e
    exact e
  let m (v : V.V) : Z ⟶ X ⊗ Q.obj := L.lift (c v) (r v)
  have e (v : V.V) (w : W.V) : m v ≫ X ◁ Q.eval w = f (v ⊗ₜ[k] w) :=
    L.lift_eval (c v) (r v) w
  let d : V.V →ₗ[k] (Z ⟶ X ⊗ Q.obj) := {
    toFun := m
    map_add' := fun u v => Q.left_ext fun w => by
      rw [add_comp,e,e,e,TensorProduct.add_tmul,map_add]
    map_smul' := fun r v => Q.left_ext fun w => by
      rw [Linear.smul_comp,e,e,← TensorProduct.smul_tmul',map_smul]
      rfl }
  have u (h : H) (v : V.V) : d (V.ρ h v) = d v ≫ a h ▷ Q.obj := by
    apply Q.left_ext
    intro w
    change m _ ≫ _ = (m _ ≫ _) ≫ _
    rw [assoc,← whisker_exchange,← assoc,e,e,first f t hb]
  refine ⟨R.lift d u,fun z => ?_,fun g hg => ?_⟩
  · induction z with
    | add x y h i => rw [map_add,comp_add,h,i,map_add]
    | tmul v w =>
      rw [independent_apply,tensorHom_def,← assoc]
      change (R.lift d u ≫ R.eval v) ≫ _ = _
      rw [R.lift_eval]
      exact e v w
  · apply P.right_ext
    intro v
    apply Q.left_ext
    intro w
    have j := hg (v ⊗ₜ[k] w)
    rw [independent_apply,tensorHom_def,← assoc] at j
    change _ = (R.lift d u ≫ R.eval v) ≫ _
    rw [R.lift_eval,j]
    exact (e v w).symm

def exterior (ha : a 1 = 𝟙 _) (hb : b 1 = 𝟙 _) :
    Points (external V W) (independent a b) where
  obj := P.obj ⊗ Q.obj
  eval := independent P.eval Q.eval
  comm := P.independent_comm Q
  universal f t := lift_external f P Q ha hb t

end Points
end SchemeAction
end CatLib