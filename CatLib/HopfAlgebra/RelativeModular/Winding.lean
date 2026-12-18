/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:48:48 +08:00
-/
module

public import CatLib.HopfAlgebra.IntegralPairingRight
public import CatLib.HopfAlgebra.Transport

/-! # Left winding and the relative Nakayama automorphism -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExtension
open Coalgebra HopfAlgebra WithConv IntegralPairing
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]

def wind (a : H →ₐ[k] k) : H →ₐ[k] H :=
  (Algebra.TensorProduct.lid k H).toAlgHom.comp
    ((Algebra.TensorProduct.map a (AlgHom.id k H)).comp (Bialgebra.comulAlgHom k H))

theorem wind_apply (a : H →ₐ[k] k) {x : H} {ι : Type*} (r : Coalgebra.Repr k x ι) :
    wind k H a x = ∑ i ∈ r.index, a (r.left i) • r.right i := by
  simp only [wind, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, ← r.eq, map_sum]
  simp

theorem pair_wind (a : H →ₐ[k] k) (x : H) (p : H →ₗ[k] k) :
    p (wind k H a x) = (toConv a.toLinearMap * toConv p).ofConv x := by
  rw [wind_apply k H a (ℛ k x), (ℛ k x).convMul_apply]
  simp

theorem wind_comp (a b : H →ₐ[k] k) (x : H) :
    wind k H b (wind k H a x) = wind k H (b.comp (wind k H a)) x := by
  have h : toConv (b.comp (wind k H a)).toLinearMap =
      toConv a.toLinearMap * toConv b.toLinearMap :=
    WithConv.ext (LinearMap.ext fun y => pair_wind k H a y b.toLinearMap)
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro p
  rw [map_sub, pair_wind, pair_wind, pair_wind, h, toConv_ofConv, mul_assoc, sub_self]

def inverse (a : H →ₐ[k] k) : H →ₐ[k] k :=
  AlgHom.ofLinearMap (a.toLinearMap ∘ₗ antipode k)
    (by simp) (fun y z => by simp [antipode_mul_antidistrib, mul_comm])

theorem cancel (a : H →ₐ[k] k) (x : H) :
    wind k H (inverse k H a) (wind k H a x) = x := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro p
  rw [map_sub, pair_wind, pair_wind, toConv_ofConv, ← mul_assoc,
    show toConv a.toLinearMap * toConv (inverse k H a).toLinearMap = 1 from
      character_inverse k H a, one_mul, ofConv_toConv, sub_self]

theorem cancel' (a : H →ₐ[k] k) (x : H) :
    wind k H a (wind k H (inverse k H a) x) = x := by
  have h := cancel k H (inverse k H a) x
  rwa [show inverse k H (inverse k H a) = a from
    AlgHom.ext fun y => character_antipode_sq k H a y] at h

def winding (a : H →ₐ[k] k) : H ≃ₐ[k] H :=
  AlgEquiv.ofAlgHom (wind k H a) (wind k H (inverse k H a))
    (AlgHom.ext (cancel' k H a)) (AlgHom.ext (cancel k H a))

variable [FiniteDimensional k H]

omit [FiniteDimensional k H] in
theorem wind_square (a : H →ₐ[k] k) (x : H) :
    wind k H a (antipode k (antipode k x)) =
      antipode k (antipode k (wind k H a x)) := by
  rw [wind_apply k H a (antipodeRepr k H (antipodeRepr k H (ℛ k x))),
    wind_apply k H a (ℛ k x)]
  simp only [antipodeRepr, map_sum, map_smul, character_antipode_sq]

/-- The character of the left action on a right integral. -/
def modular : H →ₐ[k] k := inverse k H (distinguishedCharacter k H)

theorem modular_spec {t : H} (h : t ∈ rightIntegrals (Bialgebra.counitAlgHom k H)) (x : H) :
    x * t = modular k H x • t := by
  apply (finite_antipode_bijective k H).injective
  rw [antipode_mul_antidistrib, map_smul]
  exact mul_eq_integralCharacter_smul _ (finrank_leftIntegrals k H) _
    (antipode_mem_left k H h) _

variable {B A : Type*} [Ring B] [Ring A]
    [HopfAlgebra k B] [HopfAlgebra k A] [FiniteDimensional k B] [FiniteDimensional k A]
    (f : B →ₐc[k] A)

/-- Shimizu (1.2), convolution of the restricted character with the inverse. -/
def relative : B →ₐ[k] k :=
  (inverse k B (modular k B)).comp (wind k B ((modular k A).comp f.toAlgHom))

def beta : B ≃ₐ[k] B := winding k B (relative k f)

theorem relative_apply {b : B} {ι : Type*} (r : Coalgebra.Repr k b ι) :
    relative k f b = ∑ i ∈ r.index, modular k A (f (r.left i)) *
      modular k B (antipode k (r.right i)) := by
  rw [relative, AlgHom.comp_apply, wind_apply _ _ _ r, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl

theorem beta_apply {b : B} {ι : Type*} (r : Coalgebra.Repr k b ι) :
    beta k f b = ∑ i ∈ r.index, relative k f (r.left i) • r.right i :=
  wind_apply k B _ r

theorem beta_wind (b : B) :
    f (wind k B (modular k B) (beta k f b)) = wind k A (modular k A) (f b) := by
  change f (wind k B _ (wind k B (relative k f) b)) = _
  rw [relative, ← wind_comp, cancel']
  let r := ℛ k b
  let s : Coalgebra.Repr k (f b) _ :=
    ⟨r.index, fun i => f (r.left i), fun i => f (r.right i), by
      rw [← CoalgHomClass.map_comp_comul_apply f b, ← r.eq]
      simp⟩
  rw [wind_apply k B _ r, wind_apply k A _ s, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul f _ _

end CatLib.HopfExtension
