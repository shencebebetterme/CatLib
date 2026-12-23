/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 03:23:46 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiExponent.Convolution
public import CatLib.HopfAlgebra.QuasiExponent.Naturality

/-! # Quasi-exponents modulo a nilpotent Hopf ideal -/

public section
namespace CatLib.QuasiExponent
open HopfAlgebra Coalgebra WithConv HopfExponent
open scoped RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

section
variable {k C H : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
    [Ring H] [Algebra k H] {I : Ideal H} {g : WithConv (C →ₗ[k] H)}

theorem convolution_pow_mem (hg : ∀ x, g.ofConv x ∈ I) (n : ℕ) (x : C) :
    (g^n).ofConv x ∈ I^n := by
  induction n generalizing x with
  | zero => simp [Submodule.pow_zero]
  | succ n ih =>
    rw [pow_succ,(ℛ k x).convMul_apply,Submodule.pow_succ]
    exact Submodule.sum_mem _ fun i _ => Ideal.mul_mem_mul (ih _) (hg _)

theorem convolution_nilpotent (hI : IsNilpotent I) (hg : ∀ x, g.ofConv x ∈ I) :
    IsNilpotent g := by
  obtain ⟨n,hn⟩ := hI
  refine ⟨n, WithConv.ext (LinearMap.ext fun x => ?_)⟩
  have h := convolution_pow_mem hg n x
  rwa [hn,Ideal.zero_eq_bot,Submodule.mem_bot] at h

end

universe u
variable (k : Type u) [Field k] [CharZero k] {H A : Type u} [Ring H] [Ring A]
    [HopfAlgebra k H] [HopfAlgebra k A] [FiniteDimensional k H] [FiniteDimensional k A]
    (f : H →ₐc[k] A)

theorem nilpotent_kernel (hf : Function.Surjective f) (hn : IsNilpotent (RingHom.ker f)) :
    qexp k H = Nat.lcm (qexp k A) (orderOf ((antipode k (A := H))^2)) := by
  refine Nat.dvd_antisymm ?_ (Nat.lcm_dvd (quotient k f hf) (square_order k H))
  generalize he : Nat.lcm _ _ = n
  have h : qexp k A ∣ n := he ▸ Nat.dvd_lcm_left _ _
  have d : orderOf ((antipode k (A := H))^2) ∣ n := he ▸ Nat.dvd_lcm_right _ _
  obtain ⟨m,hm⟩ := (difference_test k A n).mp h
  refine (convolution_test k H n).mpr ⟨d,?_⟩
  have a : IsNilpotent ((power k H n - 1)^m) := by
    apply convolution_nilpotent hn
    intro x
    rw [RingHom.mem_ker]
    have e := map_difference k f n m 0 x
    have t := difference_period k H d m 0
    rw [mul_zero,pow_zero,mul_one] at t
    rw [hm,LinearMap.zero_apply,t] at e
    exact e.symm
  obtain ⟨l,hl⟩ := a
  exact ⟨m*l, by rw [pow_mul,hl]⟩

/-- Torsion unipotents are trivial in characteristic zero, so a nilpotent
kernel cannot decrease the order of a grouplike. -/
theorem groupLike_quotient (hn : IsNilpotent (RingHom.ker f)) (g : GroupLike k H) :
    g.val ^ qexp k A = 1 := by
  have d := orderOf_dvd_iff_pow_eq_one.mp
    (groupLike_order k A ⟨f g.val,g.isGroupLikeElem_val.map f⟩)
  have e := congrArg GroupLike.val d
  rw [GroupLike.val_pow,GroupLike.val_one] at e
  have hg : g.val ^ qexp k A - 1 ∈ RingHom.ker f := by
    rw [RingHom.mem_ker,map_sub,map_pow,map_one,sub_eq_zero]
    exact e
  obtain ⟨n,h⟩ := hn
  have t := Ideal.pow_mem_pow hg n
  rw [h,Ideal.zero_eq_bot,Submodule.mem_bot] at t
  apply Near.torsion_eq k (dimension_pos k H) ⟨.one_right _,⟨n,t⟩⟩ _ (one_pow _)
  rw [pow_right_comm,← GroupLike.val_pow,
    orderOf_dvd_iff_pow_eq_one.mp (orderOf_groupLike_dvd_finrank k H g), GroupLike.val_one,one_pow]

theorem pivotal_quotient (hf : Function.Surjective f) (hn : IsNilpotent (RingHom.ker f))
    (g : GroupLike k H) (hg : ∀ x : H, antipode k (antipode k x) * g.val = g.val * x) :
    qexp k H = qexp k A := by
  rw [nilpotent_kernel k f hf hn]
  apply Nat.dvd_antisymm _ (Nat.dvd_lcm_left _ _)
  refine Nat.lcm_dvd dvd_rfl (orderOf_dvd_iff_pow_eq_one.mpr ?_)
  have e (n : ℕ) (x : H) : (((antipode k)^2)^n) x * g.val ^ n = g.val ^ n * x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' ((antipode k)^2),Module.End.mul_apply,pow_succ' g.val,← mul_assoc]
      change antipode k (antipode k _) * _ * _ = _
      rw [hg,mul_assoc,ih,mul_assoc]
  ext x
  simpa [groupLike_quotient k f hn g] using e (qexp k A) x

/-- Etingof–Gelaki Proposition 4.13. The Chevalley property is expressed
by a Hopf quotient whose kernel is the Jacobson radical. -/
theorem triangular_chevalley (hf : Function.Surjective f) (hr : RingHom.ker f = Ring.jacobson H)
    (q : QuasitriangularStructure k H) (tri : q.IsTriangular) :
    qexp k H = exponent k A := by
  let : IsArtinianRing H := IsArtinianRing.of_finite k H
  have : IsSemisimpleRing A := by
    have e := RingHom.quotientKerEquivOfSurjective (f := f.toAlgHom.toRingHom) hf
    change RingHom.ker f.toAlgHom.toRingHom = Ring.jacobson H at hr
    exact ((Ideal.quotEquivOfEq hr.symm).trans e).isSemisimpleRing
  have : Nontrivial H := Bialgebra.nontrivial k
  have gu : IsGroupLikeElem k q.drinfeldUnit.val := by
    apply groupLike_of_delta q.drinfeldUnit.isUnit.ne_zero
    have e := q.delta_drinfeld_of_finiteDimensional.1
    change q.R⁻¹ = TensorLeg.flipUnit q.R at tri
    rw [← tri,inv_mul_cancel,inv_one,Units.val_one,mul_one] at e
    exact e
  rw [← semisimple]
  apply pivotal_quotient k f hf (hr.symm ▸ IsSemiprimaryRing.isNilpotent) ⟨_,gu⟩
  intro x
  simp [q.antipode_sq_conjugate,mul_assoc]

end CatLib.QuasiExponent
