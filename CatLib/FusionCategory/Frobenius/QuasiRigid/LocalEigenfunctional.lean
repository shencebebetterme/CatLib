/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:40:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.TameCoboundary

/-! # A local eigenfunctional on the inertia invariants

The value of the cocycle, paired with an inertia-invariant vector,
ignores both the coboundary and the wild error in the Frobenius
relation. Inverse Frobenius acts on this functional by qλ.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module LinearMap adicCocycles
variable {A B V : Type} [Group A] [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A]
  [Group B] [TopologicalSpace B] [CompactSpace B]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {j : B →* A} {ρ : Representation ℂ A V} {I : Subgroup A} {q p ℓ : ℕ} [Fact ℓ.Prime]
  {κ : ℂ ≃+* PadicAlgCl ℓ} {a : A} {t : B} {l : ℂ}

namespace NormalInclusion
variable (N : NormalInclusion j) (P : InvariantForm ρ)
variable (z : adicCocycles κ.toRingHom (pull ρ j))

omit [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A] [CompactSpace B] [FiniteDimensional ℂ V] in
theorem invariant_power {u : V} (e : ρ (j t) u = u) (n : ℕ) :
    P.form u (eval (t^n) z) = (n : ℂ) * P.form u (eval t z) := by
  have f (v : V) : P.form u (ρ (j t) v) = P.form u v := by
    simpa only [e] using P.invariant (j t) u v
  induction n with
  | zero => rw [pow_zero,eval_one,map_zero,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [pow_succ',law,map_add]
    change P.form u (ρ (j t) (eval (t^n) z)) + _ = _
    rw [f,ih,Nat.cast_succ,add_mul,one_mul]

omit [FiniteDimensional ℂ V] in
theorem local_functional (hp : ℓ.Coprime p) (c : PlaceContinuous κ.toRingHom ρ)
    (kill : ∀ y ∈ I, Primary p y → ρ y = 1) (m : j t ∈ I)
    (st : ∀ y ∈ I, a*y*a⁻¹ ∈ I)
    (err : Primary p (((j t)^q)⁻¹ * (a * j t * a⁻¹)))
    (h : (N.coefficients ρ).h1 (κ := κ.toRingHom) (c.comp N.continuous) a
      (mkClass _ _ z) = l • mkClass _ _ z)
    {u : V} (fix : ∀ y ∈ I, ρ y u = u) :
    P.form (ρ a⁻¹ u) (eval t z) = (q*l) * P.form u (eval t z) := by
  let y := (t^q)⁻¹ * N.action a t
  have e : j y = ((j t)^q)⁻¹ * (a * j t * a⁻¹) := by
    unfold y
    rw [map_mul,map_inv,map_pow,N.conjugate]
  have py : Primary p (j y) := e.symm ▸ err
  have k : Primary p y := by
    apply (N.continuous.isClosedEmbedding N.injective).isInducing.tendsto_nhds_iff.mpr
    simpa only [Primary,Function.comp_def,map_one,map_pow] using py
  have my : j y ∈ I := by rw [e]; exact I.mul_mem (I.inv_mem (I.pow_mem m q)) (st _ m)
  have vy : eval y z = 0 := primary_cocycle_zero (σ := pull ρ j) hp z.val z.property
    y k (kill _ my py)
  have u₁ : eval (N.action a t) z = eval (t^q) z := by
    have b := law z (t^q) y
    rwa [vy,map_zero,zero_add,show t^q*y = N.action a t from mul_inv_cancel_left _ _] at b
  rw [CoefficientAction.h1_class,← map_smul] at h
  obtain ⟨v,hv⟩ := representatives h
  have w := hv (N.action a t)
  rw [CoefficientAction.z1_apply,coefficients_act,← MulAut.mul_apply,← map_mul,inv_mul_cancel,
    map_one,show (1 : MulAut B) t = t from rfl,map_smul,u₁] at w
  have u₂ : P.form u ((pull ρ j) (N.action a t) v) = P.form u v := by
    have s : ρ (j (N.action a t)) u = u := fix _ (by rw [N.conjugate]; exact st _ m)
    change P.form u (ρ (j (N.action a t)) v) = _
    simpa only [s] using P.invariant (j (N.action a t)) u v
  have u₃ : P.form u (ρ a (eval t z)) = P.form (ρ a⁻¹ u) (eval t z) := by
    simpa only [ρ.self_inv_apply] using P.invariant a (ρ a⁻¹ u) (eval t z)
  rw [← u₃,w,map_add,map_smul,map_sub,u₂,sub_self,add_zero,smul_eq_mul,
    invariant_power P z (fix _ m),mul_comm (q : ℂ) l,mul_assoc]

end NormalInclusion

end CatLib.Frobenius.External.Companion
