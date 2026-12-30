/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 06:24:30 +08:00
-/
module

public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-! # Adjoining a root and inverting the derivative

For a chosen integral element in a field over a normal domain,
the standard étale ring at the root embeds into this field. Its
elements have denominators that are powers of the derivative.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Polynomial

theorem root_localization {B L : Type} [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Field L] [Algebra B L] [Module.IsTorsionFree B L]
    {b : L} (int : IsIntegral B b)
    (nz : aeval b (derivative (minpoly B b)) ≠ 0) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra B A) (j : A →ₐ[B] L),
      Algebra.Etale B A ∧ Function.Injective j ∧ b ∈ Set.range j ∧
      ∀ a, ∃ (p : B[X]) (n : ℕ),
        j a = aeval b p * (aeval b (derivative (minpoly B b)))⁻¹ ^ n := by
  let P : StandardEtalePair B :=
    ⟨minpoly B b,minpoly.monic int,derivative (minpoly B b),1,0,1,by simp⟩
  have h : P.HasMap b := ⟨minpoly.aeval _ _,nz.isUnit⟩
  let u := P.lift b h
  have form (a : P.Ring) : ∃ (p : B[X]) (n : ℕ),
      a * aeval P.X P.g ^ n = aeval P.X p ∧ u a * aeval b P.g ^ n = aeval b p := by
    obtain ⟨p,n,e⟩ := StandardEtalePresentation.exists_mul_aeval_x_g_pow_eq_aeval_x
      ⟨P,P.X,P.hasMap_X,by rw [P.lift_X_left]; exact Function.bijective_id⟩ a
    have v := congrArg u e
    change u (a * aeval P.X P.g ^ n) = u (aeval P.X p) at v
    rw [map_mul,map_pow,← aeval_algHom_apply,← aeval_algHom_apply,
      show u P.X = b from P.lift_X _ _] at v
    exact ⟨p,n,e,v⟩
  refine ⟨_,inferInstance,inferInstance,u,inferInstance,?_,⟨P.X,P.lift_X _ _⟩,fun a => ?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨p,n,e,v⟩ := form a
    rw [ha,zero_mul] at v
    have dv : P.f ∣ p := minpoly.isIntegrallyClosed_dvd int v.symm
    rw [aeval_eq_zero_of_dvd_aeval_eq_zero dv P.hasMap_X.1] at e
    exact (P.hasMap_X.2.pow n).mul_left_eq_zero.mp e
  obtain ⟨p,n,-,v⟩ := form a
  exact ⟨p,n,(eq_mul_inv_iff_mul_eq₀ (pow_ne_zero n nz)).mpr v |>.trans
    (by rw [inv_pow])⟩

end CatLib.Frobenius.External.Companion.Affine
