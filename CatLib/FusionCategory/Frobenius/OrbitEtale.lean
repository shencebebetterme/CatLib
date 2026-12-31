/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:30:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitPairing

/-! # Finite étaleness of a free action with prescribed invariants -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace FreeAction

variable {A B G J : Type} [CommRing A] [CommRing B] [Algebra A B] [Group G]
    [MulSemiringAction G B] [Fintype J] {a b : J → B}
variable [Fintype G] [IsGaloisGroup G A B] [FaithfulSMul A B]
    {C : Type} [CommRing C] [Algebra A C]

theorem Pair.balance (h : Pair G a b) (f g : B →ₐ[A] C) (x : B) :
    ∑ i, f (a i) * g (b i * x) = ∑ j, f (x * a j) * g (b j) := by
  calc
    _ = ∑ i, ∑ j, f (a i) * g (tr A G (a j * (b i * x)) • b j) := by
        simp_rw [← Finset.mul_sum,← map_sum,h.swap.dual]
    _ = ∑ j, ∑ i, f (tr A G (b i * (x * a j)) • a i) * g (b j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [show a j * (b i * x) = b i * (x * a j) by ring,map_smul,map_smul,
          smul_mul_assoc,mul_smul_comm]
    _ = _ := by simp_rw [← Finset.sum_mul,← map_sum,h.dual]

theorem Pair.unique (h : Pair G a b) (f g : B →ₐ[A] C)
    (I : Ideal C) (sq : I^2 = ⊥)
    (e : (Ideal.Quotient.mkₐ A I).comp f = (Ideal.Quotient.mkₐ A I).comp g) : f = g := by
  let t := ∑ i, f (a i) * g (b i)
  have u : t - 1 ∈ I := by
    apply Ideal.Quotient.eq.mp
    change Ideal.Quotient.mkₐ A I t = Ideal.Quotient.mkₐ A I 1
    have d (x) : Ideal.Quotient.mkₐ A I (g x) = Ideal.Quotient.mkₐ A I (f x) :=
      DFunLike.congr_fun e.symm x
    simp only [t,map_sum,map_mul,d]
    rw [← map_one f,← h.one]
    simp
  ext x
  have m : f x - g x ∈ I := Ideal.Quotient.eq.mp (DFunLike.congr_fun e x)
  have z : (t-1) * (f x - g x) = 0 := by
    have z := Ideal.mul_mem_mul u m
    rwa [← pow_two,sq,Ideal.mem_bot] at z
  have bal : t * g x = f x * t := by
    simpa only [t,map_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc] using h.balance f g x
  rw [sub_mul,mul_sub,one_mul,bal,mul_comm (f x),sub_self,zero_sub,neg_eq_zero,sub_eq_zero] at z
  exact z

theorem Pair.etale (h : Pair G a b) : Module.Finite A B ∧ Algebra.Etale A B := by
  obtain ⟨fin,proj⟩ := h.finite (A := A)
  have ram : Algebra.FormallyUnramified A B := by
    rw [Algebra.FormallyUnramified.iff_comp_injective]
    intro C _ _ I sq f g e
    exact h.unique f g I sq e
  have fp := Module.finitePresentation_of_projective A B
  exact ⟨fin,Algebra.Etale.of_formallyUnramified_of_flat⟩

theorem etale (free : Free G B) : Module.Finite A B ∧ Algebra.Etale A B := by
  obtain ⟨J,j,a,b,h⟩ := delta free
  exact Pair.etale (G := G) (a := a) (b := b) h

end FreeAction

end CatLib.Frobenius.External.Companion.Specialization
