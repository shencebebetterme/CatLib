/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:06:29 +08:00
-/
module

public import CatLib.Modular.PointedCondensation
public import CatLib.TensorCategory.Condensation.FreeLocal

/-! # Cancellation of the nonlocal part of a higher Gauss sum -/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules.Pointed
open CategoryTheory MonoidalCategory FusionCenter TensorIdentityAut Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {A : C} [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    (r : RibbonStructure C) (ht : r.θ.hom.app A = 𝟙 A)

local notation "I" => SimpleClass C
local notation "J" => SimpleClass (LocalModules A)
local notation "t" => twistScalar ℂ r
local notation "d" => ribbonSimpleDimension r
local notation "B" => branchMatrix A
local notation "b" => ribbon ℂ A h r ht
local notation "a" => pivotalDimension ℂ r.toBraidingTwist.toPivotal A

variable (pt : ∀ g : Support A, IsTensorInvertible g.val.rep)
local notation "P" => translate pt
local notation "χ" => phase pt

section
variable [Fintype (SimpleClass C)] (n : ℤ) (cop : n.natAbs.Coprime (ribbonTwistLevel r))
include ht cop

omit [MonObj A] in
theorem phase_power (g : Support A) (i : I) (ne : χ g i ≠ 1) : χ g i ^ n ≠ 1 := by
  obtain ⟨σ,inv⟩ := inverse_power_automorphism (ribbonTwistLevel_pos r) n cop
  have f (j : I) : σ (t j ^ n) = t j := by
    rw [map_zpow₀]
    exact inv _ ((ribbonTwistLevel_dvd_iff _ _).mp dvd_rfl j)
  intro e
  apply ne
  apply mul_right_cancel₀ (show t i ≠ 0 from (Vafa.twistUnit ℂ r i).ne_zero)
  rw [one_mul,← translate_twist r ht pt g i]
  exact (f _).symm.trans (by rw [translate_twist r ht,mul_zpow,e,one_mul,f])

include h

/-- Successively remove the nontrivial eigenspaces of the simple currents.
Dividing by the eigenvalue minus one expresses each removed term as a
difference along a permutation of the labels. -/
theorem restrict_sum (s : Finset (Support A)) :
    integerGaussSum r n =
      ∑ i : I, if ∀ g ∈ s, χ g i = 1 then d i ^ 2 * t i ^ n else 0 := by
  induction s using Finset.induction_on with
  | empty => simp [integerGaussSum]
  | @insert g s _ ih =>
    let w (i : I) := d i ^ 2 * t i ^ n
    let f (i : I) := if ∀ l ∈ s, χ l i = 1 then w i / (χ g i ^ n - 1) else 0
    have dif (i : I) :
        (if ∀ l ∈ s, χ l i = 1 then w i else 0) -
        (if ∀ l ∈ insert g s, χ l i = 1 then w i else 0) = f (P g i) - f i := by
      have shift : w (P g i) = χ g i ^ n * w i := by
        unfold w
        rw [translate_dimension h r ht,translate_twist r ht,mul_zpow]
        ring
      simp only [Finset.forall_mem_insert,f,phase_translate h r ht,shift]
      by_cases hs : ∀ l ∈ s, χ l i = 1
      · rw [ite_eq_left hs,ite_eq_left hs,ite_eq_left hs]
        by_cases hg : χ g i = 1
        · rw [ite_eq_left ⟨hg,hs⟩,hg,one_zpow,one_mul,sub_self,sub_self]
        · rw [ite_eq_right (fun h' => hg h'.1),sub_zero,← sub_div]
          rw [← sub_one_mul,mul_div_cancel_left₀ _ (sub_ne_zero.mpr (phase_power r ht pt n cop g i hg))]
      · rw [ite_eq_right hs,ite_eq_right (fun h' => hs h'.2),ite_eq_right hs,ite_eq_right hs]
    rw [ih,← sub_eq_zero,← Finset.sum_sub_distrib]
    exact (Finset.sum_congr rfl fun i _ => dif i).trans (by
      rw [Finset.sum_sub_distrib,Equiv.sum_comp,sub_self])

end

include h ht

theorem dimension_forget (M : LocalModules A) :
    letI := braidedFusion ℂ A h
    letI := (braidedFusion ℂ A h).rigid
    pivotalDimension ℂ r.toBraidingTwist.toPivotal M.obj.A =
      (a) * pivotalDimension ℂ (b).toBraidingTwist.toPivotal M := by
  let := braidedFusion ℂ A h
  let := (braidedFusion ℂ A h).rigid
  have nz : ribbonTrace ℂ r A (𝟙 A) ≠ 0 := by
    rw [ribbonTrace_id_eq_pivotalDimension]
    exact algebra_nonzero h r ht
  have e := ribbonTrace_forget ℂ A h r ht nz M (𝟙 M)
  erw [(forget A).map_id,ribbonTrace_id_eq_pivotalDimension,ribbonTrace_id_eq_pivotalDimension,
    ribbonTrace_id_eq_pivotalDimension] at e
  exact e

theorem local_column [Fintype I] (j : J) :
    letI := braidedFusion ℂ A h
    letI := (braidedFusion ℂ A h).rigid
    ∑ i : I, B i j * d i = (a) * ribbonSimpleDimension (b) j :=
  (pivotalDimension_sum_simples ℂ r.toBraidingTwist.toPivotal j.rep.obj.A).symm.trans
    (dimension_forget h r ht j.rep)

theorem central_row [Fintype J] (i : I) (c : Centralizes i.rep A) :
    letI := braidedFusion ℂ A h
    letI := (braidedFusion ℂ A h).rigid
    ∑ j : J, B i j * ribbonSimpleDimension (b) j = d i := by
  let := h.1.1
  let := braidedFusion ℂ A h
  let := (braidedFusion ℂ A h).rigid
  let M : LocalModules A := ⟨_, (isLocalModule_free_iff A i.rep).mpr c⟩
  let F := (IsLocalModule A).ι
  have e (j : J) : B i j = (Module.finrank ℂ (j.rep ⟶ M) : ℂ) := by
    let u := LinearEquiv.ofBijective (F.mapLinearMap ℂ (X := M) (Y := j.rep))
      ⟨F.map_injective,F.map_surjective⟩
    rw [simple_hom_finrank_swap ℂ j.rep M,u.finrank_eq]
    exact congrArg (Nat.cast : ℕ → ℂ)
      (adjointHomLinearEquiv ℂ (RightModules.freeAdjunction A) i.rep j.rep.obj).finrank_eq
  have eq := dimension_forget h r ht M
  change pivotalDimension ℂ r.toBraidingTwist.toPivotal (i.rep ⊗ A) = _ at eq
  rw [pivotalDimension_tensor,mul_comm,pivotalDimension_sum_simples ℂ (b).toBraidingTwist.toPivotal] at eq
  simp_rw [e]
  exact mul_left_cancel₀ (algebra_nonzero h r ht) eq.symm

variable [Fintype (SimpleClass C)] [Fintype (SimpleClass (LocalModules A))]

include pt in
/-- Premodular condensation for any connected twist-free étale algebra
whose simple summands are invertible. No nonvanishing assumption on the
Gauss sums is needed. -/
theorem integerGaussSum_pointed (n : ℤ) (cop : n.natAbs.Coprime (ribbonTwistLevel r)) :
    letI := braidedFusion ℂ A h
    letI := (braidedFusion ℂ A h).rigid
    integerGaussSum r n = (a) * integerGaussSum (b) n := by
  let := braidedFusion ℂ A h
  let := (braidedFusion ℂ A h).rigid
  let l := ribbonSimpleDimension (b)
  let q := twistScalar ℂ (b)
  calc
    _ = ∑ i : I, (∑ j : J, B i j * l j) * d i * t i ^ n := by
      rw [restrict_sum h r ht pt n cop Finset.univ]
      refine Finset.sum_congr rfl fun i _ => ?_
      split
      next e =>
        have c := central_of_phase pt i fun g => e g (Finset.mem_univ _)
        rw [show (∑ j : J, B i j * l j) = d i from central_row h r ht i c,pow_two]
      next e =>
        have z (j : J) : B i j = 0 := by
          by_contra nz
          exact e fun g _ => phase_branch h r ht pt g i j nz
        simp [z]
    _ = ∑ j : J, (∑ i : I, B i j * d i) * l j * q j ^ n := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      by_cases z : B i j = 0
      · simp [z]
      have tw : t i = q j := mul_right_cancel₀ z
        ((show t i * B i j = B i j * q j from twist_restriction ℂ A h r ht i j).trans (mul_comm ..))
      rw [tw]
      ring
    _ = _ := by
      rw [integerGaussSum,Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [local_column h r ht]
      dsimp only [l,q]
      ring

end CatLib.LocalModules.Pointed
