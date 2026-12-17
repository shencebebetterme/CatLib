/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:21:44 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.CentralLineProduct
public import CatLib.GroupTheory.ExtensionRefinement

/-! # The forgetful homomorphism to self-dual extension classes -/

@[expose] public section
noncomputable section
namespace CatLib
open AbelianThreeCocycle Multiplicative
open scoped Classical
attribute [local instance] rootableByUnitsOfIsAlgClosed
universe u
variable {B k : Type u} [CommGroup B] [Field k] [Finite B] {β γ : B → B → B → kˣ}
open ExtensionH2 ScalarCocycle
namespace LagrangianExtension
variable [IsAlgClosed k] [CharZero k] (X Y : LagrangianExtension k B)

theorem ordinary_product : ∃ Z : LagrangianExtension k B,
    Z.classOf = X.classOf * Y.classOf ∧ Z.ordinary = X.ordinary * Y.ordinary := by
  obtain ⟨Z,F,_,_,p,q,e⟩ := X.contraction Y
  let r := X.underlying.surjInvRightHom
  let s := Y.underlying.surjInvRightHom
  let u (x : B) : X.fiber Y := ⟨(r x,s x),(X.degree_section r x).trans (Y.degree_section s x).symm⟩
  let v : Z.underlying.Section := ⟨fun x => F (u x),fun x => (p _).trans (X.degree_section r x)⟩
  have a (x y : X.fiber Y) : polarization Z.form.q (F x) (F y) =
      polarization X.form.q x.val.1 y.val.1 * polarization Y.form.q x.val.2 y.val.2 := by
    simp only [polarization,← map_mul,q,Subgroup.coe_mul,Prod.fst_mul,Prod.snd_mul]
    rw [div_mul_div_comm,mul_mul_mul_comm (X.form.q x.val.1) (Y.form.q x.val.2)]
  have m : Z.factorSet v = X.factorSet r * Y.factorSet s := by
    apply Subtype.ext
    funext x y
    apply MonoidHom.ext
    intro z
    rw [Z.factor_apply,Subgroup.coe_mul,Pi.mul_apply,Pi.mul_apply,MonoidHom.mul_apply,
      X.factor_apply,Y.factor_apply]
    change polarization Z.form.q (F (u x) * F (u y) / F (u (x*y))) (F (u z)) = _
    rw [← map_mul,← map_div,a]
    rfl
  refine ⟨Z,e,Subtype.ext ?_⟩
  rw [Subgroup.coe_mul,Z.ordinary_eq v,X.ordinary_eq r,Y.ordinary_eq s,m,map_mul]

def forget (k B : Type u) [Field k] [CommGroup B] [Finite B] [IsAlgClosed k] [CharZero k] :
    Classes k B →* selfDualExt k B := by
  let F : Classes k B → selfDualExt k B :=
    Quotient.lift (fun X : LagrangianExtension k B => X.ordinary) (fun X Y => X.ordinary_congr Y)
  apply MonoidHom.mk' F
  intro x y
  induction x using Quotient.inductionOn with
  | _ X =>
    induction y using Quotient.inductionOn with
    | _ Y =>
      obtain ⟨Z,e,h⟩ := X.ordinary_product Y
      change F (X.classOf * Y.classOf) = _
      rw [← e]
      exact h

theorem forget_eq : forget k B X.classOf = X.ordinary := rfl

theorem range_forget :
    (forget k B).range = (SelfDualExt.obstruction k B).ker := by
  ext a
  constructor
  · rintro ⟨x,rfl⟩
    induction x using Quotient.inductionOn with
    | _ X => exact X.obstruction_ordinary
  · intro ha
    obtain ⟨j,t,h,e⟩ := a.property
    have z (x : twoTorsion B) : j.val x x x / j.val 1 1 x = 1 :=
      (SelfDualExt.obstruction_apply e x).symm.trans
        (DFunLike.congr_fun (show SelfDualExt.obstruction k B a = 1 from ha) x)
    obtain ⟨X,f⟩ := h.realize z
    exact ⟨X.classOf,Subtype.ext (f.trans e)⟩

end LagrangianExtension
end CatLib
