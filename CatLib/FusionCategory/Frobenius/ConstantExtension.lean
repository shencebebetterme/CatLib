/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:38:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ConstantRelations
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.Ring.Hom.InjSurj

/-! # Integrality after scalar extension from the complete base to the algebraic constants -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Scalars

variable {B S C Ω Γ : Type} [CommRing B] [CommRing S] [Field C] [Field Ω]
    [Algebra C Ω] {i : B →+* C} {e : B →+* S} {j : S →+* Ω}
open scoped TensorProduct

variable [Algebra B S] [Algebra B C]

theorem represent (z : C ⊗[B] S) :
    ∃ (I : Type) (_ : Fintype I) (a : I → C) (x : I → S), ∑ l, a l ⊗ₜ[B] x l = z := by
  induction z using TensorProduct.inductionOn with
  | tmul a x => exact ⟨Unit,inferInstance,fun _ => a,fun _ => x,by simp⟩
  | add u v h t =>
    obtain ⟨I,m,a,x,rfl⟩ := h
    obtain ⟨J,n,b,y,rfl⟩ := t
    exact ⟨I ⊕ J,inferInstance,Sum.elim a b,Sum.elim x y,by simp [Fintype.sum_sum_type]⟩

namespace Conjugates

variable (D : Conjugates (algebraMap B C) (algebraMap B S) j Γ)
include D

theorem inj_tensor (l : C ⊗[B] S →ₐ[C] Ω)
    (comm : ∀ c x, l (c ⊗ₜ[B] x) = c • j x) : Injective l := by
  rw [injective_iff_map_eq_zero]
  intro z
  obtain ⟨I,m,a,x,rfl⟩ := represent z
  intro h
  have u : lin (j ∘ x) Finset.univ a = 0 := by simpa only [map_sum,comm,lin,Function.comp_apply] using h
  let f := (Algebra.TensorProduct.includeRight : S →ₐ[B] C ⊗[B] S)
  have t (b) : f.toRingHom (algebraMap B S b) =
      algebraMap C (C ⊗[B] S) (algebraMap B C b) := by
    rw [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,f.commutes,IsScalarTower.algebraMap_apply B C]
  have v := D.transfer f.toRingHom t x Finset.univ a u
  change ∑ i, a i • ((1:C) ⊗ₜ[B] x i) = 0 at v
  simpa only [TensorProduct.smul_tmul',smul_eq_mul,mul_one] using v

theorem domain : IsDomain (C ⊗[B] S) := by
  let _ : Algebra B Ω := ((algebraMap C Ω).comp (algebraMap B C)).toAlgebra
  have : IsScalarTower B C Ω := IsScalarTower.of_algebraMap_eq' rfl
  let h : S →ₐ[B] Ω := { j with commutes' := D.commute }
  let l : C ⊗[B] S →ₐ[C] Ω := Algebra.TensorProduct.lift (Algebra.ofId C Ω) h
    (fun _ _ => Commute.all _ _)
  apply Function.Injective.isDomain l
  exact D.inj_tensor l (fun c x => by
    rw [Algebra.smul_def]; exact Algebra.TensorProduct.lift_tmul _ _ _ _ _)

end Conjugates
end Scalars

end CatLib.Frobenius.External.Companion.Specialization
