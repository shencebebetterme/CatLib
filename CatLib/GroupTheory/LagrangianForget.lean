/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:19:57 +08:00
-/
module

public import CatLib.GroupTheory.LagrangianPairing
public import CatLib.GroupTheory.ObstructionSurjective

/-! # Forgetting the quadratic form of a Lagrangian extension -/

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

def underlying : GroupExtension (B →* kˣ) X.E B where
  inl := X.mark
  rightHom := X.p
  inl_injective := X.mark_injective
  range_inl_eq_ker_rightHom := X.mark_range
  rightHom_surjective := X.surjective

theorem central : HasAction 1 X.underlying := fun x χ => mul_comm x (X.mark χ)

variable (σ : X.underlying.Section)

def factorSet : scalarCocycles B (B →* kˣ) := ⟨factor σ,factor_cocycle X.central σ⟩

theorem degree_section (x : B) : X.p (σ x) = x := σ.rightHom_section x

theorem factor_apply (x y z : B) :
    (X.factorSet σ).val x y z =
      polarization X.form.q (σ x * σ y / σ (x*y)) (σ z) := by
  have a := factor_spec σ x y
  rw [a,mul_div_cancel_right]
  change factor σ x y z = polarization X.form.q (X.mark (factor σ x y)) (σ z)
  rw [X.mark_value,X.degree_section σ]

theorem paired : SectionPairing (X.factorSet σ)
    (fun x y => polarization X.form.q (σ x) (σ y)) := by
  constructor
  · intro x y
    simp only [polarization,mul_comm]
  · intro x y z
    rw [← X.form.polar_mul,factor_spec σ,X.form.polar_mul]
    change polarization X.form.q (X.mark (factor σ x y)) (σ z) * _ = _
    rw [X.mark_value,X.degree_section σ]
    rfl

def ordinary : selfDualExt k B :=
  ⟨ofAdd (extensionClass X.central),X.factorSet X.underlying.surjInvRightHom,_,
    X.paired _,rfl⟩

theorem ordinary_eq : X.ordinary.val = classes _ _ (X.factorSet σ) :=
  congrArg ofAdd (extensionClass_eq X.central σ)

theorem ordinary_eq_iff :
    X.ordinary = Y.ordinary ↔ Nonempty (X.underlying.Equiv Y.underlying) := by
  rw [← extensionClass_eq_iff X.central Y.central,← Subtype.val_inj]
  exact Equiv.apply_eq_iff_eq ofAdd

theorem ordinary_one_iff : X.ordinary = 1 ↔ Nonempty X.underlying.Splitting := by
  rw [← extensionClass_eq_zero_iff X.central,← Subtype.val_inj]
  exact Equiv.apply_eq_iff_eq ofAdd

theorem ordinary_congr (e : X.Equivalent Y) : X.ordinary = Y.ordinary := by
  obtain ⟨f,p,q⟩ := e
  let r := X.underlying.surjInvRightHom
  let s : Y.underlying.Section := ⟨fun x => f (r x),fun x => (p _).trans (X.degree_section r x)⟩
  have a : X.factorSet r = Y.factorSet s := by
    apply Subtype.ext
    funext x y
    apply MonoidHom.ext
    intro z
    rw [X.factor_apply,Y.factor_apply]
    change _ = polarization Y.form.q (f (r x) * f (r y) / f (r (x*y))) (f (r z))
    simp only [polarization,← map_mul,← map_div,q]
  exact Subtype.ext (by rw [X.ordinary_eq r,Y.ordinary_eq s,a])

theorem obstruction_ordinary : SelfDualExt.obstruction k B X.ordinary = 1 := by
  let r := X.underlying.surjInvRightHom
  let j := X.factorSet r
  let t (x y : B) := polarization X.form.q (r x) (r y)
  have h : SectionPairing j t := X.paired r
  let q : quadraticForms X.E kˣ := ⟨X.form.q,X.form.inv,X.form.polar_mul⟩
  apply MonoidHom.ext
  intro x
  rw [SelfDualExt.obstruction_apply (X.ordinary_eq r).symm]
  have xx : x.val * x.val = 1 := (pow_two x.val).symm.trans x.property
  have e := h.mul x x x
  rw [xx,h.one] at e
  have a : t x x * t x x = 1 := by
    have r2 : r x ^ 2 ∈ X.p.ker := by
      rw [MonoidHom.mem_ker,pow_two,map_mul,X.degree_section r,xx]
    have b := X.isotropic _ r2
    change q.val (r x ^ 2) = 1 at b
    rw [quadratic_pow] at b
    change bilinear q (r x) (r x) * bilinear q (r x) (r x) = 1
    rw [bilinear_self,← pow_two,← pow_two,← pow_mul]
    exact b
  have d := congrArg (j.val 1 1) xx
  rw [map_mul,map_one] at d
  exact div_eq_one.mpr (mul_right_cancel (e.symm.trans (a.trans d.symm)))

end LagrangianExtension
end CatLib
