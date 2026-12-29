/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:59:09 +08:00
-/
module

public import CatLib.FusionCategory.Center.CongruenceTheorem
public import CatLib.FusionCategory.Center.CyclotomicDiagonals
public import CatLib.Modular.VacuumMoment

/-! # Coprime twist moments at twist-fixed labels

The same power automorphism applies to all entries between twist-fixed
labels. If a column vanishes on even-order twists, its second moment
uses a unit congruent to two on the odd part of the conductor.

The general formula extends the vacuum calculation of Ce Shen in
`Indicators/RegularUnit`. The support reduction is the case at two of
Palcoux's formula (4.3), *Grothendieck rings of complex fusion categories:
rank 5*.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory CongruenceProjection
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
  (p : PivotalStructure C) (hs : p.IsSpherical)
  (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist)
local notation "N" => ribbonTwistLevel r
local notation "S" => centerNormalizedS p r
local notation "T" => twistScalar ℂ r
local notation "L" => SimpleClass (Center C)

include hs ht

theorem coprime_moments (q : ℕ) (co : q.Coprime N) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ v w : L, T v = 1 → T w = 1 →
      ∑ i, S i w * T i ^ q * S v i = σ (S v w) := by
  let M := centerCongruenceMatrices p hs r ht
  obtain ⟨γ,_,diag⟩ := centerCyclotomicDiagonals p hs r ht M
  let u := (-(ZMod.unitOfCoprime q co))⁻¹
  have hu : (↑u⁻¹ : ZMod N) = -(q : ZMod N) := by simp [u]
  refine ⟨(γ u).toRatAlgEquiv,fun v w hv hw => ?_⟩
  have a := M.twist_fixed_moment v w (by rw [hv,inv_one]) (by rw [hw,inv_one]) q u hu
  simp only [inv_inv] at a
  exact a.trans (diag u v w)

theorem odd_support_moments :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ v : L, T v = 1 →
      (∀ i, S v i ≠ 0 → Odd (orderOf (T i))) → ∀ w : L, T w = 1 →
      ∑ i, S w i * T i ^ 2 * S i v = σ (S v w) := by
  obtain ⟨a,b,hb,hN⟩ := Nat.exists_eq_two_pow_mul_odd (ribbonTwistLevel_pos r).ne'
  have co : (b+2).Coprime N := by
    rw [hN]
    have odd : Odd (b+2) := hb.add_even (even_two)
    apply Nat.Coprime.mul_right (odd.coprime_two_right.pow_right a)
    simpa using hb.coprime_two_left
  obtain ⟨σ,hσ⟩ := coprime_moments p hs r ht _ co
  refine ⟨σ,fun v hv supp w hw => ?_⟩
  rw [← hσ v w hv hw]
  apply Finset.sum_congr rfl
  intro i _
  rw [show S w i = S i w from congrArg (· / _) (sMatrix_swap r w i),
    show S i v = S v i from congrArg (· / _) (sMatrix_swap r i v)]
  by_cases z : S v i = 0
  · simp [z]
  have ord : orderOf (T i) ∣ N :=
    orderOf_dvd_iff_pow_eq_one.mpr ((ribbonTwistLevel_dvd_iff r N).mp dvd_rfl i)
  rw [hN] at ord
  have eq := ((supp i z).coprime_two_right.pow_right a).dvd_of_dvd_mul_left ord
  rw [pow_add,orderOf_dvd_iff_pow_eq_one.mp eq,one_mul]

end CatLib.FusionCenter
