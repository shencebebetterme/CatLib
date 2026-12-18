/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:53:11 +08:00
-/
module

public import CatLib.HopfAlgebra.RelativeModular.Projective
public import CatLib.HopfAlgebra.RelativeModular.Criterion
public import CatLib.HopfAlgebra.Opposite

/-! # Twisted Frobenius extensions of finite Hopf algebras over any field -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExtension
open Coalgebra HopfAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {B A : Type*} [Ring B] [Ring A]
    [HopfAlgebra k B] [HopfAlgebra k A] [FiniteDimensional k B] [FiniteDimensional k A]
    (f : B →ₐc[k] A)

/-- Antipode transport from left projectivity to right projectivity. -/
theorem projective_right (hf : Function.Injective f) :
    letI := Module.compHom A (RingHom.op f.toAlgHom.toRingHom)
    Module.Finite Bᵐᵒᵖ A ∧ Module.Projective Bᵐᵒᵖ A := by
  let := Module.compHom A (RingHom.op f.toAlgHom.toRingHom)
  let := Module.compHom A f.toAlgHom.toRingHom
  have : IsScalarTower k Bᵐᵒᵖ A := ⟨fun t b x => by
    change x * f (t • b.unop) = t • (x * f b.unop)
    rw [map_smul, mul_smul_comm]⟩
  refine ⟨Module.Finite.of_restrictScalars_finite k Bᵐᵒᵖ A, ?_⟩
  have : Module.Projective B A := projective_left k f hf
  let s := (MulOpposite.antipodeAlgEquivOp (finite_antipode_bijective k B)).toRingEquiv
  have inv : RingHomInvPair s.toRingHom s.symm.toRingHom :=
    ⟨RingHom.ext s.symm_apply_apply, RingHom.ext s.apply_symm_apply⟩
  have : RingHomInvPair s.symm.toRingHom s.toRingHom := ⟨inv.comp_eq₂, inv.comp_eq⟩
  let e : A ≃ₛₗ[s.toRingHom] A :=
    { (LinearEquiv.ofBijective _ (finite_antipode_bijective k A)).toAddEquiv with
      map_smul' := by
        intro b x
        change antipode k (f b * x) = antipode k x * f (antipode k b)
        rw [antipode_mul_antidistrib, antipode_bialgHom] }
  exact Module.Projective.of_equiv (σ' := s.symm.toRingHom) e

/-- A is finite projective on the right, with a twisted comparison on the left. -/
def Frobenius (u : B ≃ₐ[k] B) : Prop :=
  letI := Module.compHom A (RingHom.op f.toAlgHom.toRingHom)
  Module.Finite Bᵐᵒᵖ A ∧ Module.Projective Bᵐᵒᵖ A ∧ ∃ e, Intertwines k f u e

theorem fischman_montgomery_schneider (hf : Function.Injective f) :
    Frobenius k f (beta k f) := by
  obtain ⟨h,p⟩ := projective_right k f hf
  exact ⟨h,p,comparison k f, twisted k f⟩

theorem extension_iff (hf : Function.Injective f) :
    Frobenius k f AlgEquiv.refl ↔ (modular k A).comp f.toAlgHom = modular k B := by
  obtain ⟨h,p⟩ := projective_right k f hf
  exact ⟨fun u => (frobenius_iff k f).mp u.2.2,
    fun e => ⟨h,p,(frobenius_iff k f).mpr e⟩⟩

end CatLib.HopfExtension
