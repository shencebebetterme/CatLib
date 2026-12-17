/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 20:42:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RigidIntegrality
public import CatLib.FusionCategory.Frobenius.RankTwoSpan

/-! # Quasi-unipotence of products of commuting twists -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Module Disk ArtinBraid ColoredBraid Sphere
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {g h : G}

private theorem unip_mul {A B : End ℂ V} (c : Commute A B)
    (a : IsNilpotent (A - 1)) (b : IsNilpotent (B - 1)) : IsNilpotent (A*B - 1) := by
  have d : Commute (A-1) B := c.sub_left (Commute.one_left _)
  have e : Commute ((A-1)*B) (B-1) :=
    (d.mul_left (Commute.refl B)).sub_right (Commute.one_right _)
  simpa only [sub_mul,one_mul,sub_add_sub_cancel] using e.isNilpotent_add (d.isNilpotent_mul_right a) b

private theorem unip_pow {A : End ℂ V} (a : IsNilpotent (A-1)) (k : ℕ) :
    IsNilpotent (A^k - 1) := by
  induction k with
  | zero => rw [pow_zero,sub_self]; exact ⟨1,pow_one _⟩
  | succ k ih =>
    rw [pow_succ]
    exact unip_mul ((Commute.refl A).pow_left k) ih a

theorem QuasiUnipotent.mul (a : QuasiUnipotent ρ g) (b : QuasiUnipotent ρ h)
    (c : Commute g h) : QuasiUnipotent ρ (g*h) := by
  obtain ⟨m,hm,a⟩ := a
  obtain ⟨n,hn,b⟩ := b
  refine ⟨m*n,Nat.mul_pos hm hn,?_⟩
  rw [c.mul_pow,map_mul]
  apply unip_mul (((c.pow_left _).pow_right _).map ρ)
  · rw [pow_mul,map_pow]; exact unip_pow a n
  · rw [Nat.mul_comm,pow_mul,map_pow]; exact unip_pow b m

theorem QuasiUnipotent.inv (a : QuasiUnipotent ρ g) : QuasiUnipotent ρ g⁻¹ := by
  obtain ⟨m,hm,a⟩ := a
  refine ⟨m,hm,?_⟩
  rw [inv_pow]
  have c : Commute (ρ (g^m) - 1) (ρ (g^m)⁻¹) :=
    ((Commute.refl (g^m)).inv_right.map ρ).sub_left (Commute.one_left _)
  have b := c.isNilpotent_mul_right a
  rw [sub_mul,one_mul,← map_mul,mul_inv_cancel,map_one] at b
  exact isNilpotent_neg_iff.mp (by rw [neg_sub]; exact b)

theorem QuasiUnipotent.root {m : ℕ} (hm : 0 < m) (e : QuasiUnipotent ρ (g^m)) :
    QuasiUnipotent ρ g := by
  obtain ⟨k,hk,a⟩ := e
  exact ⟨m*k,Nat.mul_pos hm hk,by rw [pow_mul]; exact a⟩

theorem quasi_product {I : Type*} {n : ℕ} {w : Fin n → I} {σ : Representation ℂ (stabilizer w) V}
    (p : ∀ b ∈ twists (stabilizer w), QuasiUnipotent σ b)
    {a : GroupOn n} (e : TwistProduct a) : QuasiUnipotent σ (e.colored w) := by
  induction e with
  | disk e => exact p _ e
  | inv _ ih => exact ih.inv
  | mul _ _ c ih jh => exact ih.mul jh (Subtype.ext c.eq)

theorem QuasiUnipotent.integral (a : QuasiUnipotent ρ g) {x : ℂ}
    (e : End.HasEigenvalue (ρ g) x) : IsIntegral ℤ x := by
  obtain ⟨m,hm,h⟩ := a
  rw [map_pow] at h
  obtain ⟨v,hv⟩ := (e.pow m).exists_hasEigenvector
  have h' : End.HasEigenvalue ((ρ g)^m - 1) (x^m - 1) := by
    apply End.hasEigenvalue_of_hasEigenvector (x := v)
    refine ⟨End.mem_eigenspace_iff.mpr ?_,hv.2⟩
    rw [LinearMap.sub_apply,hv.apply_eq_smul,End.one_apply,sub_smul,one_smul]
  have eq := sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp (h'.isNilpotent_of_isNilpotent h))
  exact IsIntegral.of_pow hm (eq.symm ▸ isIntegral_one)

theorem QuasiUnipotent.trace [FiniteDimensional ℂ V] (a : QuasiUnipotent ρ g) :
    IsIntegral ℤ (LinearMap.trace ℂ V (ρ g)) := by
  simpa only [pow_one] using trace_pow_isIntegral_of_integral_eigenvalues
    (ρ g) (fun _ => a.integral) 1

theorem QuasiUnipotent.det_two [FiniteDimensional ℂ V] (a : QuasiUnipotent ρ g)
    (d : finrank ℂ V = 2) : IsIntegral ℤ (LinearMap.det (ρ g)) := by
  let := Module.nontrivial_of_finrank_pos (show 0 < finrank ℂ V by omega)
  obtain ⟨x,hx⟩ := End.exists_eigenvalue (ρ g)
  obtain ⟨v,hv⟩ := hx.exists_hasEigenvector
  have eq := RankTwo.square d (ρ g) v
  rw [hv.apply_eq_smul,map_smul,hv.apply_eq_smul] at eq
  have det : LinearMap.det (ρ g) = LinearMap.trace ℂ V (ρ g) * x - x*x := by
    apply smul_left_injective ℂ hv.2
    simp only [sub_smul,mul_smul]
    rw [eq,sub_sub_cancel]
  rw [det]
  exact (a.trace.mul (a.integral hx)).sub ((a.integral hx).mul (a.integral hx))

end CatLib.Frobenius.External
