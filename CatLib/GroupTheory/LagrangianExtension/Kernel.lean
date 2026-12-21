/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:50:19 +08:00
-/
module

public import CatLib.GroupTheory.LagrangianExtension.Coordinates
public import CatLib.GroupTheory.LagrangianExtension.Natural

/-! # The kernel of forgetting the quadratic form as an additive functor -/
@[expose] public section
noncomputable section
namespace CatLib.LagrangianExtension
open SelfDualExt AbelianThreeCocycle Multiplicative
universe u
variable {A B k : Type u} [CommGroup A] [CommGroup B] [Field k] [IsAlgClosed k]
  [CharZero k] [Finite B] [Finite A]
attribute [local instance] rootableByUnitsOfIsAlgClosed
set_option backward.isDefEq.respectTransparency false


abbrev K (k B : Type u) [Field k] [CommGroup B] [IsAlgClosed k] [CharZero k] [Finite B] :=
  (forget k B).ker

def represent (k B : Type u) [Field k] [CommGroup B] [IsAlgClosed k] [CharZero k] [Finite B] :
    quadraticForms B kˣ →* K k B :=
  (fromForms k B).codRestrict _ fun q => by rw [K,← range_fromForms]; exact ⟨q,rfl⟩

theorem represent_surj : Function.Surjective (represent k B) := by
  rintro ⟨x,h⟩
  change x ∈ (forget k B).ker at h
  rw [← range_fromForms] at h
  obtain ⟨q,rfl⟩ := h
  exact ⟨q,rfl⟩

theorem represent_one (q : quadraticForms B kˣ) :
    represent k B q = 1 ↔ ∃ b : B →* B →* kˣ, ∀ x, b x x = q.val x := by
  rw [← Subtype.val_inj]
  change fromForms k B q = 1 ↔ _
  rw [← MonoidHom.mem_ker,ker_fromForms]
  exact exists_congr fun b => ⟨fun e x => congrFun (congrArg Subtype.val e) x,
    fun e => Subtype.ext (funext e)⟩

def onKernel (f : A →* B) : K k B →* K k A :=
  ((baseChange f).comp (K k B).subtype).codRestrict _ (fun x => by
    change forget k A (baseChange f x.val) = 1
    rw [forget_natural,show forget k B x.val = 1 from x.property,map_one])

theorem onKernel_rep (f : A →* B) (q : quadraticForms B kˣ) :
    onKernel f (represent k B q) = represent k A (pullForm f q) :=
  Subtype.ext (fromForms_natural f q)

theorem onKernel_mul (f g : A →* B) :
    onKernel (k := k) (f*g) = onKernel f * onKernel g := by
  apply MonoidHom.ext
  intro x
  obtain ⟨q,rfl⟩ := represent_surj x
  let b : A →* A →* kˣ := MonoidHom.mk' (fun x => (bilinear q (f x)).comp g)
    fun x y => MonoidHom.ext fun z => by simp
  have e : pullForm (f*g) q =
      bicharacterTrace k A b * (pullForm f q * pullForm g q) :=
    Subtype.ext (funext fun x => quadratic_mul q _ _)
  have h : represent k A (bicharacterTrace k A b) = 1 :=
    (represent_one _).mpr ⟨b,fun _ => rfl⟩
  rw [MonoidHom.mul_apply,onKernel_rep,onKernel_rep,onKernel_rep,e,map_mul,h,one_mul,map_mul]

def kernelSystem (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    AdditiveInvariant.{u,u+1} where
  obj B _ _ := CommGrpCat.of (K k B)
  map := MonoidHom.mk' onKernel onKernel_mul
  id := by
    intro B _ _
    apply MonoidHom.ext
    intro x
    obtain ⟨q,rfl⟩ := represent_surj x
    exact onKernel_rep (MonoidHom.id B) q
  comp g f x := by
    obtain ⟨q,rfl⟩ := represent_surj x
    exact (onKernel_rep (g.comp f) q).trans
      ((onKernel_rep f (pullForm g q)).symm.trans
        (congrArg (onKernel f) (onKernel_rep g q).symm))

end CatLib.LagrangianExtension
