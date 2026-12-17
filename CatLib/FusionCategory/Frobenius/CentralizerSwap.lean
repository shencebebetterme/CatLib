/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 22:04:19 +08:00
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The centralizer after removing one eigenspace

For an injection a and a surjection b the commutant of ab maps onto
the commutant of ba. Choosing splittings describes the remaining
freedom as an arbitrary map from a complement of im(a) into ker(b).
This dimension formula also applies to nonsemisimple operators.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Reflection
open Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def central (A : End ℂ V) : Submodule ℂ (End ℂ V) where
  carrier := {T | ∀ v, T (A v) = A (T v)}
  zero_mem' := by intro v; simp
  add_mem' := fun {T U} h k v => by rw [LinearMap.add_apply,h,k,LinearMap.add_apply,map_add]
  smul_mem' := fun c T h v => by rw [LinearMap.smul_apply,h,LinearMap.smul_apply,map_smul]

def cent (A : End ℂ V) := finrank ℂ (central A)

theorem cent_translate (A : End ℂ V) (z : ℂ) : cent (A - z • 1) = cent A := by
  have eq : central (A - z • 1) = central A := by
    ext T
    change (∀ v, T ((A - z • 1) v) = (A - z • 1) (T v)) ↔ (∀ v, T (A v) = A (T v))
    simp
  unfold cent; rw [eq]

theorem cent_scale (A : End ℂ V) {z : ℂ} (nz : z ≠ 0) : cent (z • A) = cent A := by
  have eq : central (z • A) = central A := by
    ext T
    change (∀ v, T ((z • A) v) = (z • A) (T v)) ↔ (∀ v, T (A v) = A (T v))
    simp [smul_right_inj nz]
  unfold cent; rw [eq]

variable (a : W →ₗ[ℂ] V) (b : V →ₗ[ℂ] W) (r : V →ₗ[ℂ] W) (s : W →ₗ[ℂ] V)
    (hr : ∀ w, r (a w) = w) (hs : ∀ w, b (s w) = w)

private def rest (hr : ∀ w, r (a w) = w) : V →ₗ[ℂ] LinearMap.ker r :=
  (LinearMap.id - a.comp r).codRestrict _ fun v => by
    change r (v - a (r v)) = 0
    rw [map_sub,hr,sub_self]

private def extend (hr : ∀ w, r (a w) = w) (hs : ∀ w, b (s w) = w) :
    central (b.comp a) × (LinearMap.ker r →ₗ[ℂ] LinearMap.ker b) →ₗ[ℂ] central (a.comp b) where
  toFun P :=
    ⟨(a.comp (P.1.val.comp r)) +
      (s.comp (P.1.val.comp (b.comp ((LinearMap.ker r).subtype.comp (rest a r hr))))) +
      (LinearMap.ker b).subtype.comp (P.2.comp (rest a r hr)),by
        intro v
        have zero : rest a r hr (a (b v)) = 0 := by
          apply Subtype.ext
          change a (b v) - a (r (a (b v))) = 0
          rw [hr,sub_self]
        have aux : b ((P.2 (rest a r hr v)).val) = 0 := (P.2 _).property
        simp only [LinearMap.add_apply,LinearMap.comp_apply,Submodule.subtype_apply,zero,
          map_zero,add_zero,hr,map_add,hs,aux]
        rw [← map_add a]
        change _ = a (b (a _) + P.1.val (b (v - a (r v))))
        have eq : P.1.val (b (a (r v))) = b (a (P.1.val (r v))) := P.1.property _
        rw [map_sub,map_sub,eq,add_sub_cancel]⟩
  map_add' P Q := by
    apply Subtype.ext
    ext v
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,LinearMap.add_apply,
      LinearMap.comp_apply,Submodule.subtype_apply,map_add]
    abel
  map_smul' c P := by
    apply Subtype.ext
    ext v
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,LinearMap.smul_apply,
      LinearMap.add_apply,LinearMap.comp_apply,Submodule.subtype_apply,map_smul,smul_add,RingHom.id_apply]

include hr hs in
private theorem extend_bijective : Function.Bijective (extend a b r s hr hs) := by
  have atA (P) (w : W) :
      (extend a b r s hr hs P).val (a w) = a (P.1.val w) := by
    have zero : rest a r hr (a w) = 0 := Subtype.ext (show a w - a (r (a w)) = 0 by rw [hr,sub_self])
    simp [extend,hr,zero]
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨T,K⟩ h
    have zero : T = 0 := by
      apply Subtype.ext
      ext w
      apply (show Function.Injective a from Function.LeftInverse.injective hr)
      have e := atA (T,K) w
      rw [h] at e
      exact e.symm.trans (map_zero a).symm
    subst T
    suffices K = 0 from Prod.ext rfl this
    ext w
    have rest_eq : rest a r hr w.val = w := by
      apply Subtype.ext
      change w.val - a (r w.val) = _
      rw [show r w.val = 0 from w.property,map_zero,sub_zero]
    have e := LinearMap.congr_fun (congrArg Subtype.val h) w.val
    simpa [extend,rest_eq] using e
  intro T
  let H := r.comp (T.val.comp a)
  have hb (v : V) : H (b v) = b (T.val v) := by
    change r (T.val (a (b v))) = _
    rw [show T.val (a (b v)) = a (b (T.val v)) from T.property v,hr]
  have ha (w : W) : T.val (a w) = a (H w) := by
    have e : T.val (a (b (s w))) = a (b (T.val (s w))) := T.property _
    rwa [← hb,hs] at e
  have comm : H ∈ central (b.comp a) := by
    intro w
    change H (b (a w)) = b (a (H w))
    rw [hb,ha]
  let K : LinearMap.ker r →ₗ[ℂ] LinearMap.ker b :=
    ((T.val - s.comp (H.comp b)).comp (LinearMap.ker r).subtype).codRestrict _ fun v => by
      change b (T.val v.val - s (H (b v.val))) = 0
      rw [map_sub,hs,hb,sub_self]
  refine ⟨(⟨H,comm⟩,K),?_⟩
  apply Subtype.ext
  ext v
  change a (H (r v)) + s (H (b (v - a (r v)))) +
    (T.val (v - a (r v)) - s (H (b (v - a (r v))))) = T.val v
  rw [map_sub T.val,ha]
  abel

theorem cent_swap [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (inj : Function.Injective a) (onto : Function.Surjective b) :
    cent (a.comp b) = cent (b.comp a) + (finrank ℂ V - finrank ℂ W)^2 := by
  obtain ⟨r,h⟩ := a.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  obtain ⟨s,k⟩ := b.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have hr (w) : r (a w) = w := LinearMap.congr_fun h w
  have hs (w) : b (s w) = w := LinearMap.congr_fun k w
  have dim (f : V →ₗ[ℂ] W) (hf : Function.Surjective f) :
      finrank ℂ (LinearMap.ker f) = finrank ℂ V - finrank ℂ W := by
    have e := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hf,finrank_top] at e
    omega
  have e := (LinearEquiv.ofBijective _ (extend_bijective a b r s hr hs)).finrank_eq
  rw [finrank_prod,Module.finrank_linearMap,dim b onto,dim r (fun w => ⟨a w,hr w⟩)] at e
  rw [pow_two]
  exact e.symm

end CatLib.Frobenius.Reflection
