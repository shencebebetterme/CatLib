/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:27:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CommutantProjection
public import CatLib.FusionCategory.Frobenius.NormalRestriction
public import CatLib.FusionCategory.Frobenius.GeometricQuotient

/-! # Equivariant projection to the centralizer of a normal subgroup

Restrict a semisimple representation to a normal subgroup. Its endomorphism
algebra is semisimple, so the trace pairing is perfect on that algebra.
Orthogonal projection onto it commutes with the ambient conjugation action.
This works for infinite groups without a choice of invariant metric.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap Representation
open scoped MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {B V : Type} [Group B] [AddCommGroup V] [Module ℂ V]

/-- Equivariant linear projections onto all normal fixed spaces. -/
def InvariantProjections (α : Representation ℂ B V) : Prop :=
  ∀ (H : Subgroup B), H.Normal → ∃ P : End ℂ V,
    (∀ v, P v ∈ (pull α H.subtype).invariants) ∧
    (∀ v ∈ (pull α H.subtype).invariants, P v = v) ∧
    ∀ g v, P (α g v) = α g (P v)

theorem normal_fixed {α : Representation ℂ B V} {H : Subgroup B} [h : H.Normal]
    (g : B) {v : V} (m : v ∈ (pull α H.subtype).invariants) :
    α g v ∈ (pull α H.subtype).invariants := by
  intro x
  have e : α (g⁻¹ * x.1 * g) v = v := m ⟨g⁻¹ * x.1 * g,by simpa only [inv_inv] using h.conj_mem x.1 x.2 g⁻¹⟩
  have a := congrArg (α g) e
  rw [← End.mul_apply, ← map_mul, mul_assoc g⁻¹, mul_inv_cancel_left, map_mul, End.mul_apply] at a
  exact a

variable [FiniteDimensional ℂ V] {ρ : Representation ℂ B V}

/-- The trace detects every endomorphism in the commutant. -/
theorem trace_separates_commutant (ss : ρ.IsSemisimpleRepresentation)
    {T : End ℂ V} (m : T ∈ (ρ.linHom ρ).invariants)
    (h : ∀ S ∈ (ρ.linHom ρ).invariants, trace ℂ V (S * T) = 0) : T = 0 := by
  let f := IntertwiningMap.equivAlgEnd ρ
  have : Module.Finite ℂ[B] ρ.asModule := Module.Finite.of_restrictScalars_finite ℂ _ _
  have : IsSemisimpleModule ℂ[B] ρ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp ss
  have : IsSemisimpleRing (End ℂ[B] ρ.asModule) := IsSemisimpleRing.moduleEnd _ _
  let z : IntertwiningMap ρ ρ := {
    toLinearMap := T
    isIntertwining' := by
      intro g
      change T * ρ g = ρ g * T
      have e : ρ g * (T * ρ g⁻¹) = T := m g
      conv_lhs =>
        rw [← e, mul_assoc, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] }
  obtain ⟨e, he, hI⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {f z})
  have hm : e ∈ Ideal.span {f z} := hI.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hm
  have he₀ : e = 0 := by
    apply f.symm.injective
    rw [map_zero]
    apply IntertwiningMap.ext
    apply LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero
      (show IsIdempotentElem (f.symm e).toLinearMap from congrArg IntertwiningMap.toLinearMap
        (show f.symm e * f.symm e = f.symm e by rw [← map_mul, he.eq]))
    rw [← ha, map_mul, f.symm_apply_apply]
    apply h (f.symm a).toLinearMap
    intro g
    have eq : (f.symm a).toLinearMap * ρ g⁻¹ = ρ g⁻¹ * (f.symm a).toLinearMap := (f.symm a).isIntertwining' _
    change ρ g * ((f.symm a).toLinearMap * ρ g⁻¹) = (f.symm a).toLinearMap
    rw [eq, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have hm' : f z ∈ Ideal.span {e} := hI ▸ Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hm'
  change z.toLinearMap = _
  have hg : f z = 0 := by rw [← hb, he₀, mul_zero]
  rw [show z = 0 from f.injective (hg.trans (map_zero f).symm)]
  rfl

private def tracePair (S : Submodule ℂ (End ℂ V)) :
    End ℂ V →ₗ[ℂ] Module.Dual ℂ S :=
  LinearMap.mk₂ ℂ (fun x y => trace ℂ V (y.val * x))
    (by intros; rw [mul_add, map_add])
    (by intros; rw [mul_smul_comm, map_smul])
    (by intros; rw [Submodule.coe_add, add_mul, map_add])
    (by intros; rw [Submodule.coe_smul_of_tower, smul_mul_assoc, map_smul])

omit [FiniteDimensional ℂ V] in
private theorem pair_conjugate (ρ : Representation ℂ B V) (g : B) (x y : End ℂ V) :
    trace ℂ V (y * (ρ.linHom ρ g x)) = trace ℂ V (ρ.linHom ρ g⁻¹ y * x) := by
  change trace ℂ V (y * (ρ g * (x * ρ g⁻¹))) = trace ℂ V (ρ g⁻¹ * (y * ρ g⁻¹⁻¹) * x)
  rw [inv_inv, ← mul_assoc, ← mul_assoc, trace_mul_comm, mul_assoc (ρ g⁻¹)]

theorem adjoint_projections (ss : ρ.IsSemisimpleRepresentation) :
    InvariantProjections (ρ.linHom ρ) := by
  intro H hH
  let S := (pull (ρ.linHom ρ) H.subtype).invariants
  let f := tracePair S ∘ₗ S.subtype
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    apply Subtype.ext
    apply trace_separates_commutant (Boundary.normal_restriction ρ H ss) x.2
    exact fun y hy => DFunLike.congr_fun hx (⟨y,hy⟩ : S)
  let e := LinearEquiv.ofInjectiveOfFinrankEq f inj Subspace.dual_finrank_eq.symm
  let p := e.symm.toLinearMap ∘ₗ tracePair S
  refine ⟨S.subtype ∘ₗ p, fun v => (p v).2, ?_, ?_⟩
  · intro v m
    exact congrArg S.subtype (e.symm_apply_apply (⟨v,m⟩ : S))
  intro g v
  let x : S := ⟨ρ.linHom ρ g (p v).val, normal_fixed g (p v).2⟩
  change (p (ρ.linHom ρ g v)).val = x.val
  apply congrArg Subtype.val
  apply e.injective
  change e (e.symm (tracePair S _)) = e x
  rw [e.apply_symm_apply]
  apply LinearMap.ext
  intro y
  change trace ℂ V (y.1 * (ρ.linHom ρ g v)) =
    trace ℂ V (y.1 * (ρ.linHom ρ g (p v).1))
  rw [pair_conjugate, pair_conjugate]
  exact DFunLike.congr_fun (e.apply_symm_apply (tracePair S v)).symm
    (⟨ρ.linHom ρ g⁻¹ y.1, normal_fixed g⁻¹ y.2⟩ : S)

end CatLib.Frobenius.External.Companion
