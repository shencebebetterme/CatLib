/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:51:00 +08:00
-/
module

public import CatLib.HopfAlgebra.RelativeModular.Extension

/-! # The Frobenius criterion for Hopf extensions -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExtension
open Coalgebra HopfAlgebra WithConv IntegralPairing
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]

theorem counit_wind (a : H →ₐ[k] k) (x : H) :
    counit (R := k) (wind k H a x) = a x := by
  rw [pair_wind, show toConv (counit (R := k) (A := H)) = 1 from rfl, mul_one]
  rfl

theorem wind_counit (x : H) : wind k H (Bialgebra.counitAlgHom k H) x = x := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro p
  rw [map_sub, pair_wind, show toConv (Bialgebra.counitAlgHom k H).toLinearMap = 1 from rfl,
    one_mul, ofConv_toConv, sub_self]

variable {B A : Type*} [Ring B] [Ring A]
    [HopfAlgebra k B] [HopfAlgebra k A] [FiniteDimensional k B] [FiniteDimensional k A]
    (f : B →ₐc[k] A)

theorem counit_beta (b : B) : counit (R := k) (beta k f b) = relative k f b :=
  counit_wind k B _ b

theorem modular_beta (b : B) :
    modular k B (beta k f b) = modular k A (f b) := by
  rw [← counit_wind k B, ← counit_wind k A, ← beta_wind,
    CoalgHomClass.counit_comp_apply f]

theorem relative_iff :
    relative k f = Bialgebra.counitAlgHom k B ↔ (modular k A).comp f.toAlgHom = modular k B := by
  constructor
  · intro h
    apply AlgHom.ext
    intro b
    change modular k A (f b) = modular k B b
    rw [← modular_beta]
    change modular k B (wind k B (relative k f) b) = _
    rw [h, wind_counit]
  · intro h
    apply AlgHom.ext
    intro b
    rw [← counit_beta]
    change counit (R := k) (wind k B (relative k f) b) = _
    rw [relative, h, ← wind_comp, cancel]
    rfl

/-- Any untwisted bimodule comparison forces the relative character to be trivial.
The change of comparison is an automorphism of the right regular module. -/
theorem trivial_of_comparison (e : A ≃ₗ[k] rightHom k f)
    (h : Intertwines k f (AlgEquiv.refl) e) :
    relative k f = Bialgebra.counitAlgHom k B := by
  let t := (comparison k f).trans e.symm
  have he (x : A) : e (t x) = comparison k f x := e.apply_symm_apply _
  have hr (x : A) : t x = t 1 * x := by
    apply e.injective
    refine Subtype.ext (LinearMap.ext fun y => ?_)
    rw [h.2, he, he, ← (twisted k f).2, one_mul]
  have hl (b : B) : t (f b) = f (beta k f b) * t 1 := by
    apply e.injective
    refine Subtype.ext (LinearMap.ext fun y => ?_)
    rw [h.1, he, he, ← mul_one (f b), (twisted k f).1]
    rfl
  let eps := Bialgebra.counitAlgHom k A
  have hn : eps (t 1) ≠ 0 := by
    obtain ⟨x, hx⟩ := t.surjective 1
    rw [hr] at hx
    intro hz
    have u := congrArg eps hx
    rw [map_mul, hz, zero_mul, map_one] at u
    exact zero_ne_one u
  apply AlgHom.ext
  intro b
  have eq := congrArg eps ((hr (f b)).symm.trans (hl b))
  rw [map_mul, map_mul, mul_comm (eps (t 1))] at eq
  have u := mul_right_cancel₀ hn eq
  change counit (R := k) (f b) = counit (R := k) (f (beta k f b)) at u
  rw [CoalgHomClass.counit_comp_apply f, CoalgHomClass.counit_comp_apply f, counit_beta] at u
  exact u.symm

theorem frobenius_iff :
    (∃ e, Intertwines k f (AlgEquiv.refl) e) ↔
      (modular k A).comp f.toAlgHom = modular k B := by
  rw [← relative_iff]
  refine ⟨fun ⟨e,h⟩ => trivial_of_comparison k f e h, fun h => ?_⟩
  have u : beta k f = AlgEquiv.refl := by
    ext b
    change wind k B (relative k f) b = b
    rw [h, wind_counit]
  exact ⟨comparison k f, u ▸ twisted k f⟩

end CatLib.HopfExtension
