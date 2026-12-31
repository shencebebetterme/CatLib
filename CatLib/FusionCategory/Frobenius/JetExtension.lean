/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 14:58:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.JetSubrings
public import CatLib.FusionCategory.Frobenius.OrbitEtale

/-! # Unique extension of jets over formally étale algebras -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

namespace Infinitesimal

open Polynomial Affine.Jets
variable {A B E : Type} [CommRing A] [CommRing B] [CommRing E] {q : ℕ}

variable [Algebra A B]

theorem smooth [Algebra.FormallySmooth A B] (h : 0 < q)
    (f : A →+* Truncated B q) (e : ∀ a, reduce h (f a) = algebraMap A B a) :
    ∃ τ : B →+* Truncated B q, (∀ a, τ (algebraMap A B a) = f a) ∧
      ∀ b, reduce h (τ b) = b := by
  let _ := f.toAlgebra
  let g : Truncated B q →ₐ[A] B := ⟨reduce h,e⟩
  have sur : Surjective g := fun x => ⟨ct q x,reduce_ct h x⟩
  have small : IsNilpotent (RingHom.ker g) := ⟨q,nil h⟩
  let τ := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A B) g sur small
  exact ⟨τ.toRingHom,τ.commutes,Algebra.FormallySmooth.liftOfSurjective_apply
    (AlgHom.id A B) g sur small⟩

theorem unique [Algebra.FormallyUnramified A B] (h : 0 < q)
    (u v : B →+* Truncated E q)
    (base : ∀ a, u (algebraMap A B a) = v (algebraMap A B a))
    (res : ∀ b, reduce h (u b) = reduce h (v b)) : u = v := by
  let _ := (v.comp (algebraMap A B)).toAlgebra
  let f : B →ₐ[A] Truncated E q := ⟨u,base⟩
  let g : B →ₐ[A] Truncated E q := ⟨v,fun _ => rfl⟩
  exact congrArg AlgHom.toRingHom (Algebra.FormallyUnramified.ext' (reduce h)
    ⟨q,nil h⟩ f g res)

theorem restrict_etale [Algebra.FormallyEtale A B] (h : 0 < q)
    (j : B →+* E) (inj : Injective j)
    (τ : E →+* Truncated E q) (r : ∀ x, reduce h (τ x) = x)
    (m : ∀ a, τ (j (algebraMap A B a)) ∈ (changeRing q j).range) :
    ∀ b, τ (j b) ∈ (changeRing q j).range := by
  obtain ⟨f,e⟩ := preimage (p := (τ.comp j).comp (algebraMap A B)) (change_inj q inj) m
  have t (a) : reduce h (f a) = algebraMap A B a :=
    inj (by rw [← reduce_change,e,RingHom.comp_apply,RingHom.comp_apply,r])
  obtain ⟨u,v,l⟩ := smooth h f t
  have eq : (changeRing q j).comp u = τ.comp j := by
    apply unique (A := A) h
    · intro a
      rw [RingHom.comp_apply,v,e]
      rfl
    intro b
    rw [RingHom.comp_apply,reduce_change,l,RingHom.comp_apply,r]
  exact fun b => ⟨u b,RingHom.congr_fun eq b⟩

end Infinitesimal

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
