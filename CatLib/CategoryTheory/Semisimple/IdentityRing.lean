/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 10:57:37 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.LinearTransformations
public import CatLib.CategoryTheory.Semisimple.EndRing
public import Mathlib.CategoryTheory.Preadditive.Schur

/-! # Semisimplicity of the ring of natural endomorphisms of the identity -/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C]
  (k : Type*) [Field k] [Linear k C] (split : IsSplit k C)
  (ss : ∀ X : C, IsFiniteSemisimple X)

/-- Evaluation on simples is multiplicative. -/
def identityRing : End (𝟭 C) ≃+* (∀ i : SimpleClass C, End i.rep) := by
  let e := componentsLinearEquiv k split ss (𝟭 C) (𝟭 C)
  exact {
    toFun := fun t i => End.of (t.asHom.app i.rep)
    invFun := fun g => End.of (e.symm fun i => (g i).asHom)
    left_inv := fun t => End.ext (e.symm_apply_apply t.asHom)
    right_inv := fun g => funext fun i => End.ext (congrFun
      (e.apply_symm_apply (fun j => (g j).asHom)) i)
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }

include k split ss in
theorem identity_semisimple [Finite (SimpleClass C)] : IsSemisimpleRing (End (𝟭 C)) :=
  (identityRing k split ss).symm.isSemisimpleRing

omit [Field k] [Linear k C] in
theorem square_zero_identity [IsSemisimpleRing (End (𝟭 C))] (x : End (𝟭 C))
    (z : x*x = 0) : x = 0 := by
  have commute (y : End (𝟭 C)) : x*y = y*x := by
    apply End.ext
    ext V
    exact x.asHom.naturality (y.asHom.app V)
  apply Ideal.mem_bot.mp
  rw [← IsSemisimpleRing.jacobson_eq_bot (End (𝟭 C)),← Ideal.jacobson_bot,Ideal.mem_jacobson_iff]
  intro y
  refine ⟨1 - y*x,Ideal.mem_bot.mpr ?_⟩
  rw [mul_assoc,sub_mul,one_mul,mul_assoc,← mul_assoc x,commute y,mul_assoc y x,z,mul_zero,
    mul_zero,sub_zero,add_sub_cancel,sub_self]

end CatLib.Semisimple
