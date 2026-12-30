/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 03:07:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ResidueDuality
import CatLib.FusionCategory.Frobenius.PrimeToInclusion

/-! # Frobenius on a residue in the presence of wild inertia

On a sufficiently small cover, a wild correction acts trivially on
the extension system and every cocycle vanishes on it. This applies
even when only a power of Frobenius belongs to the arithmetic cover.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 210000

variable {A B V : Type} [Group A] [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A]
  [Group B] [TopologicalSpace B] [CompactSpace B]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {p q ℓ : ℕ} [Fact ℓ.Prime] [Fact p.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {α : Representation ℂ B V} {j : B →* A} {a : A} {t : B}

theorem NormalInclusion.tame_eval (N : NormalInclusion j) (hp : ℓ ≠ p)
    (h : Primary p ((t^q)⁻¹ * N.action a t))
    (c : PlaceContinuous κ.toRingHom α) (triv : α t = 1)
    (small : ∀ b, nearOne (matrixPlace V κ (α b))) (n : ℕ)
    (y : adicCocycles κ.toRingHom α) :
    eval (N.action (a^n) t) y = ((q^n : ℕ) : ℂ) • eval t y := by
  let u := (t^q)⁻¹ * N.action a t
  have e : N.action a t = t^q * u := (mul_inv_cancel_left _ _).symm
  have aux (m : ℕ) : α (N.action (a^m) t) = 1 ∧
      eval (N.action (a^m) t) y = ((q^m : ℕ) : ℂ) • eval t y := by
    induction m with
    | zero =>
      rw [pow_zero,pow_zero,map_one,Nat.cast_one,one_smul]
      exact ⟨triv,rfl⟩
    | succ m ih =>
      have pr : Primary p (N.action (a^m) u) := by
        apply Primary.reflect N.continuous N.injective
        rw [N.conjugate]
        exact (h.map j N.continuous).conjugate _
      have k := kills_other_primes c small (N.action (a^m) u) ⟨p,Fact.out,hp,pr⟩
      have z : eval (N.action (a^m) u) y = 0 := by
        exact primary_cocycle_zero ((Nat.coprime_primes Fact.out Fact.out).mpr hp)
          y.val y.property _ pr k
      rw [pow_succ a,map_mul,MulAut.mul_apply,e,map_mul,map_pow,law,z,map_zero,zero_add,
        map_mul,map_pow,k,ih.1,one_pow,one_mul,eval_pow_fixed y ih.1,ih.2,smul_smul,
        pow_succ' q,Nat.cast_mul]
      exact ⟨rfl,rfl⟩
  exact (aux n).2

end CatLib.Frobenius.External.Companion
