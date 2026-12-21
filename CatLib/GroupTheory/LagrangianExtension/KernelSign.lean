/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:53:55 +08:00
-/
module

public import CatLib.GroupTheory.LagrangianExtension.Kernel
public import CatLib.GroupTheory.LagrangianExtension.SignPower
public import CatLib.GroupTheory.LagrangianExtension.Generator

/-! # The cyclic kernel in sign coordinates -/
@[expose] public section
noncomputable section
namespace CatLib.LagrangianExtension
open SelfDualExt AbelianThreeCocycle Multiplicative
universe u
variable {A B k : Type u} [CommGroup A] [CommGroup B] [Field k] [IsAlgClosed k]
  [CharZero k] [Finite B] [Finite A]
attribute [local instance] rootableByUnitsOfIsAlgClosed
set_option backward.isDefEq.respectTransparency false
open QuadraticSign SwapCohomology


def signHom (k B : Type u) [Field k] [CommGroup B] :
    quadraticForms B kˣ →* Multiplicative (torsion (Characters k B)) :=
  MonoidHom.mk' (fun q : quadraticForms B kˣ =>
    ofAdd (⟨Additive.ofMul (sign q),Additive.toMul.injective
      (MonoidHom.ext (sign_two q))⟩ : torsion (Characters k B))) (by
    intro q r
    apply toAdd.injective
    apply Subtype.ext
    apply Additive.toMul.injective
    exact MonoidHom.ext fun x => mul_pow (q.val x) (r.val x) (Nat.card B))

variable [IsCyclic B]

omit [CharZero k] in
theorem signHom_surj : Function.Surjective (signHom k B) := by
  intro χ
  obtain ⟨q,e⟩ := QuadraticSign.realize χ.toAdd.val.toMul
    (congrArg Additive.toMul (show χ.toAdd.val + χ.toAdd.val = 0 from χ.toAdd.property))
  exact ⟨q,toAdd.injective (Subtype.ext (Additive.toMul.injective e))⟩

theorem signHom_ker : (represent k B).ker = (signHom k B).ker := by
  apply SetLike.ext
  intro q
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,represent_one]
  constructor
  · rintro ⟨b,h⟩
    exact toAdd.injective (Subtype.ext (Additive.toMul.injective (sign_diagonal q b h)))
  · intro h
    exact diagonal_of_sign q (congrArg (fun x => x.toAdd.val.toMul) h)

def signCoordinates (k B : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    [CommGroup B] [Finite B] [IsCyclic B] :
    K k B ≃* Multiplicative (torsion (Characters k B)) :=
  ((QuotientGroup.quotientKerEquivOfSurjective (represent k B) represent_surj).symm.trans
    (QuotientGroup.quotientMulEquivOfEq signHom_ker)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (signHom k B) signHom_surj)

theorem signCoordinates_rep (q : quadraticForms B kˣ) :
    signCoordinates k B (represent k B q) = signHom k B q := by
  let e := QuotientGroup.quotientKerEquivOfSurjective (represent k B) represent_surj
  let d := QuotientGroup.quotientMulEquivOfEq (signHom_ker (k := k) (B := B))
  let c := QuotientGroup.quotientKerEquivOfSurjective (signHom k B) signHom_surj
  change c (d (e.symm (e (QuotientGroup.mk q)))) = _
  rw [e.symm_apply_apply]
  rfl

end CatLib.LagrangianExtension
