/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:26:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WittRoots

/-! # Independence of polynomial parameters by reduction -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

open IntermediateField CatLib.Frobenius.External.Companion.Specialization.Witt WittVector
attribute [local instance] witt_zero

variable {k K E : Type} [Field k] [Field K] [Algebra k K] [Fintype E] {n m p : ℕ}
    [Fact p.Prime] [CharP k p] [CharP K p] [PerfectRing k p] [PerfectRing K p]
    {a y : E → Kˣ} {L : IntermediateField k K}
    {f : ∀ i, Flag k (values a) i n} {c Y : E → (W p K)ˣ}
open MvPolynomial

variable {v : E → W p K}

omit [Fintype E] [CharP k p] [CharP K p] [PerfectRing k p] [PerfectRing K p] in
theorem reduce_eval (f : MvPolynomial E (W p k)) :
    WittVector.constantCoeff (eval₂Hom (embed p k K) v f) =
      aeval (R := k) (WittVector.constantCoeff ∘ v) (MvPolynomial.map WittVector.constantCoeff f) := by
  rw [map_eval₂Hom]
  change _ = eval₂Hom (algebraMap k K) _ _
  rw [eval₂Hom_map_hom]
  rfl

omit [Fintype E] [PerfectRing K p] in
theorem lift_inj (h : AlgebraicIndependent k (WittVector.constantCoeff ∘ v)) :
    Injective (eval₂Hom (embed p k K) v) := by
  let u := eval₂Hom (embed p k K) v
  suffices d : ∀ n : ℕ, ∀ f, u f = 0 → C ((p:W p k)^n) ∣ f by
    apply (injective_iff_map_eq_zero _).mpr
    intro f e
    apply MvPolynomial.ext
    intro i
    change f.coeff i = 0
    apply IsHausdorff.haus (I := Ideal.span {(p:W p k)}) inferInstance
    intro n
    have q := (C_dvd_iff_dvd_coeff _ _).mp (d n f e) i
    simpa only [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top,Ideal.span_singleton_pow,
      Ideal.mem_span_singleton,zero_sub,dvd_neg,sub_zero] using q
  intro n
  induction n with
  | zero => intro f e; simp
  | succ n ih =>
    intro f e
    have r : MvPolynomial.map WittVector.constantCoeff f = 0 := by
      apply (algebraicIndependent_iff_injective_aeval.mp h)
      rw [← reduce_eval,map_zero,e,map_zero]
    obtain ⟨g,t⟩ := (C_dvd_iff_map_hom_eq_zero _ _ witt.ker f).mpr r
    have ug : u g = 0 := by
      rw [t,map_mul] at e
      refine (mul_eq_zero.mp e).resolve_left ?_
      change eval₂Hom (embed p k K) v (C _) ≠ 0
      rw [eval₂Hom_C,map_natCast]
      exact p_nonzero p K
    rw [pow_succ',map_mul,t]
    exact mul_dvd_mul_left _ (ih _ ug)

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
