/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 02:36:45 +08:00
-/
module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Scott's inequality for the common centralizer of a pair

Apply the fixed-space inequality to conjugation on endomorphisms.
The trace pairing identifies the common fixed spaces of the action and
its dual. No complete reducibility assumption is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Scott
open Module LinearMap
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem trace_detects {x : End k V} (h : ∀ y, trace k V (x * y) = 0) : x = 0 := by
  apply LinearMap.ext
  intro v
  apply (Module.forall_dual_apply_eq_zero_iff k (x v)).mp
  intro f
  have e : x * f.smulRight v = f.smulRight (x v) := by
    ext w
    simp
  have z := h (f.smulRight v)
  rwa [e,trace_smulRight] at z

def pairing : End k V ≃ₗ[k] Dual k (End k V) := by
  let e : End k V →ₗ[k] Dual k (End k V) :=
    { toFun := fun x => (trace k V).comp (LinearMap.mulLeft k x)
      map_add' := by intros;ext;simp [add_mul]
      map_smul' := by intros;ext;simp }
  apply LinearEquiv.ofBijective e
  have inj : Function.Injective e := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x z
    exact trace_detects fun y => LinearMap.congr_fun z y
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq ..).symm).mp inj⟩

def diff (a : V ≃ₗ[k] V) : End k V →ₗ[k] End k V :=
  a.conj.toLinearMap - LinearMap.id

omit [FiniteDimensional k V] in
theorem diff_apply (a : V ≃ₗ[k] V) (x : End k V) : diff a x = a.conj x - x := rfl

omit [FiniteDimensional k V] in
theorem fixed (a : V ≃ₗ[k] V) (x : End k V) :
    x ∈ ker (diff a) ↔ a.conj x = x := by rw [mem_ker,diff_apply,sub_eq_zero]

theorem orthogonal (a : V ≃ₗ[k] V) (x : End k V)
    (h : ∀ y ∈ range (diff a), pairing x y = 0) :
    x ∈ ker (diff a) := by
  rw [fixed]
  apply sub_eq_zero.mp
  apply trace_detects
  intro y
  obtain ⟨w,rfl⟩ := a.conj.surjective y
  have e : a.conj x * a.conj w = a.conj (x * w) := by ext;simp
  have z : trace k V (x * (a.conj w - w)) = 0 := h _ ⟨w,rfl⟩
  rw [sub_mul,e,map_sub,trace_conj']
  rw [mul_sub,map_sub] at z
  exact sub_eq_zero.mpr (sub_eq_zero.mp z).symm

theorem codimension (a b : V ≃ₗ[k] V) :
    finrank k (End k V) ≤ finrank k (range (diff a) ⊔ range (diff b) : Submodule k _) +
      finrank k (ker (diff a) ⊓ ker (diff b) : Submodule k _) := by
  let P := range (diff a) ⊔ range (diff b)
  let Q := ker (diff a) ⊓ ker (diff b)
  let e : End k V ≃ₗ[k] Dual k (End k V) := pairing
  have le : P.dualAnnihilator.map e.symm.toLinearMap ≤ Q := by
    rintro _ ⟨f,hf,rfl⟩
    have z : ∀ x ∈ P, pairing (e.symm f) x = 0 := by
      rw [show pairing (e.symm f) = f from e.apply_symm_apply f]
      exact (Submodule.mem_dualAnnihilator _).mp hf
    exact ⟨orthogonal a _ (fun y h => z y (Submodule.mem_sup_left h)),
      orthogonal b _ (fun y h => z y (Submodule.mem_sup_right h))⟩
  have d := Submodule.finrank_mono le
  rw [← (P.dualAnnihilator.equivMapOfInjective _ e.symm.injective).finrank_eq] at d
  exact (Subspace.finrank_add_finrank_dualAnnihilator_eq P).symm.le.trans (Nat.add_le_add_left d _)

theorem inequality (a b : V ≃ₗ[k] V) :
    finrank k (ker (diff a)) + finrank k (ker (diff b)) + finrank k (ker (diff (a.trans b))) ≤
      (finrank k V)^2 + 2 * finrank k (ker (diff a) ⊓ ker (diff b) : Submodule k _) := by
  let P := ker (diff (a.trans b))
  let f := (diff a).comp P.subtype
  have h (x : P) : b.conj (a.conj x.val) = x.val :=
    (fixed (a.trans b) _).mp x.property
  have le : range f ≤ range (diff a) ⊓ range (diff b) := by
    rintro _ ⟨x,rfl⟩
    refine ⟨⟨x.val,rfl⟩,⟨-a.conj x.val,?_⟩⟩
    change _ = diff a x.val
    rw [diff_apply,diff_apply,map_neg,h,neg_sub_neg]
  have kl : (ker f).map P.subtype ≤ ker (diff a) ⊓ ker (diff b) := by
    rintro _ ⟨x,hx,rfl⟩
    have t : x.val ∈ ker (diff a) := hx
    have e := h x
    rw [(fixed _ _).mp t] at e
    exact ⟨t,(fixed _ _).mpr e⟩
  have kf := Submodule.finrank_mono kl
  rw [← ((ker f).equivMapOfInjective _ P.subtype_injective).finrank_eq] at kf
  have pf := f.finrank_range_add_finrank_ker
  have lf := Submodule.finrank_mono le
  have d := codimension a b
  have w := Submodule.finrank_sup_add_finrank_inf_eq (range (diff a)) (range (diff b))
  have da := (diff a).finrank_range_add_finrank_ker
  have db := (diff b).finrank_range_add_finrank_ker
  have ee : finrank k (End k V) = (finrank k V)^2 := by rw [Module.finrank_linearMap,pow_two]
  change _ + finrank k P ≤ _
  omega

end CatLib.Scott
