/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:48:59 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.RankOneClebschGordan
public import CatLib.HopfAlgebra.Quantum.MinusculeSpecialization
public import CatLib.Models.SlTwo.GenericParameter
public import CatLib.FusionCategory.Grothendieck.Grothendieck
public import CatLib.HopfAlgebra.Quantum.IntegralDual
public import CatLib.TensorCategory.Semisimple.SimpleTensorUnit

/-! # The generic rank-one quantum tensor rule

The fundamental module comes from the two-point minuscule orbit.
All the cyclic highest quotients at infinite order are simple. The
fundamental tensor splitting implies the general product rule in the
Grothendieck ring by a two-step recurrence, without semisimplicity
of the ambient module category.
-/

@[expose] public section
namespace CatLib.SlTwo.Generic
open CategoryTheory MonoidalCategory CategoryTheory.Limits
open QuantumGroup QuantumGroup.Lusztig
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

/-- Rank one at a complex level outside the rationals. -/
noncomputable def datum {κ : ℂ} (irr : ∀ r : ℚ, κ ≠ (r : ℂ)) : Datum ℂ (Fin 1) where
  A := fun _ _ => 2
  diag := fun _ => rfl
  offDiag_nonpos i j h := (h (Subsingleton.elim i j)).elim
  d := fun _ => 1
  pos := fun _ => Nat.zero_lt_one
  symm := fun _ _ => rfl
  q := genericParameter 1 κ
  admissible _ := by
    rw [pow_one]
    let q := genericParameter 1 κ
    have ho : orderOf ((q : ℂ)^2) = 0 := orderOf_exp_parameter_sq irr one_ne_zero
    intro h
    have e : (q : ℂ)^2 = 1 := by
      rw [pow_two]
      exact (congrArg ((q : ℂ) * ·) h).trans (mul_inv_cancel₀ q.ne_zero)
    simp [e] at ho

theorem infiniteOrder {κ : ℂ} (irr : ∀ r : ℚ, κ ≠ (r : ℂ)) :
    orderOf (((datum irr).param 0 : ℂ)^2) = 0 := by
  simp only [Datum.param, datum, pow_one]
  exact orderOf_exp_parameter_sq irr one_ne_zero

variable (D : Datum ℂ (Fin 1))

/-- The two weights ±1 form the minuscule orbit. Tensoring the highest
line with itself realizes every nonnegative integral highest weight. -/
theorem realizable (n : ℕ) : Realizable D (fun _ => n) := by
  let o : MinusculeOrbit D.A Bool := {
    label := ⟨fun a _ => if a then 1 else -1, by
      intro a b h
      have := congrFun h 0
      cases a <;> cases b <;> simp_all⟩
    reflect := fun _ a => !a
    coord := by
      intro i a j
      rw [Subsingleton.elim j i, D.diag]
      cases a <;> norm_num
    bound := by intro a i; cases a <;> norm_num }
  let X : WeightModule D := ⟨o.representation D, Bool, o.weightBasis D⟩
  have h : Realizable D (fun _ => 1) := by
    refine ⟨X, o.basis D true, o.highest D true _ (fun _ => rfl), (o.basis D).ne_zero _, ?_⟩
    change X.p.proj _ (X.p.basis true) = _
    rw [WeightBasis.proj_basis, ite_eq_left (by rfl)]
    rfl
  have e : n • (fun _ : Fin 1 => (1 : ℕ)) = (fun _ => n) := by funext i; simp
  rw [← e]
  exact h.nsmul n

variable (inf : orderOf ((D.param 0 : ℂ)^2) = 0)
include inf in
theorem factorial (n : ℕ) : quantumFactorial (D.param 0) n ≠ 0 := by
  have hn : (D.param 0 : ℂ) ≠ (D.param 0 : ℂ)⁻¹ := D.admissible 0
  induction n with
  | zero => simp
  | succ n ih =>
    rw [quantumFactorial_succ]
    exact mul_ne_zero ih (fun h => by
      have hd := (quantumInteger_eq_zero_iff _ hn _).mp h
      simp [inf] at hd)

/-- The simple string of highest weight n. -/
noncomputable abbrev V (n : ℕ) := RankOne.line D n (factorial D inf n) (realizable D n)

/-- Tensoring with the fundamental module splits before taking classes. -/
theorem split (n : ℕ) :
    Nonempty (V D inf 1 ⊗ V D inf (n+1) ≅ V D inf n ⊞ V D inf (n+2)) :=
  RankOne.split D n (factorial D inf n) (realizable D n)
    (factorial D inf 1) (factorial D inf _) (factorial D inf _)
    (realizable D 1) (realizable D _) (realizable D _)

noncomputable def cls (n : ℕ) : GrothendieckRing (WeightModule D) :=
  GrothendieckRing.of (V D inf n)

theorem cls_zero : cls D inf 0 = 1 := by
  have z : GradedHighest (fun _ => 0) (WeightModule.unit D) (1 : ℂ) := by
    refine ⟨unit_boundedHighest D, one_ne_zero (α := ℂ), ?_⟩
    have e := (WeightBasis.unit D).proj_basis 0 ()
    rw [ite_eq_left (show (WeightBasis.unit D).degree () = 0 from rfl),
      show (WeightBasis.unit D).basis () = (1 : ℂ) from Module.Basis.singleton_apply Unit ℂ ()] at e
    exact e
  obtain ⟨f,hf⟩ := RankOne.map_of_top D 0 (factorial D inf 0) (realizable D 0)
    (WeightModule.HasIntegralWeights.unit _) z
  let : Simple (WeightModule.unit D) := RingCategory.simpleUnit (C := WeightModule D) ℂ
  have : IsIso f := isIso_of_hom_simple hf
  exact (GrothendieckRing.of_iso (asIso f)).trans GrothendieckRing.of_unit

theorem cls_step (n : ℕ) :
    cls D inf 1 * cls D inf (n+1) = cls D inf n + cls D inf (n+2) := by
  unfold cls
  rw [← GrothendieckRing.of_tensor, GrothendieckRing.of_iso (split D inf n).some]
  exact GrothendieckRing.of_shortExact _
    (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact

section
local notation "a" => cls D inf

private theorem comm (m : ℕ) : Commute (a 1) (a m) := by
  induction m using Nat.twoStepInduction with
  | zero => rw [cls_zero]; exact Commute.one_right _
  | one => exact Commute.refl _
  | more m hm hp =>
    rw [show a (m+2) = a 1 * a (m+1) - a m by rw [cls_step, add_sub_cancel_left]]
    exact ((Commute.refl _).mul_right hp).sub_right hm

private theorem recurrence (m d : ℕ) : a (m+1) * a (m+d+1) = a d + a m * a (m+d+2) := by
  induction m with
  | zero => simpa [cls_zero] using (cls_step D inf d)
  | succ m ih =>
    rw [show (m+1)+d = m+d+1 by omega,
      show a (m+2) = a 1 * a (m+1) - a m by rw [cls_step, add_sub_cancel_left],
      sub_mul, (comm D inf (m+1)).eq, mul_assoc, cls_step, mul_add, ih]
    abel

/-- The complete rank-one tensor rule in the Grothendieck ring of the
divided-power weight category, for arbitrary ordered weights m ≤ m+d. -/
theorem clebschGordan (m d : ℕ) :
    a m * a (m+d) = ∑ i ∈ Finset.range (m+1), a (d+2*i) := by
  induction m generalizing d with
  | zero => simp [cls_zero]
  | succ m ih =>
    rw [Nat.succ_add, recurrence, add_assoc m d 2, ih,
      Finset.sum_range_succ' (fun i => a (d+2*i)), add_comm (a d)]
    simp only [mul_zero, add_zero]
    apply congrArg (· + a d)
    apply Finset.sum_congr rfl
    intro i _
    rw [show d+2+(2*i) = d+2*(i+1) by omega]

/-- Symmetry of multiplication on the string classes follows from their
recursion even without a braiding on the whole category. -/
theorem commute (m n : ℕ) : Commute (a m) (a n) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [cls_zero]; exact Commute.one_right _
  | one => exact (comm D inf m).symm
  | more n hn hp =>
    rw [show a (n+2) = a 1 * a (n+1) - a n by rw [cls_step, add_sub_cancel_left]]
    exact ((comm D inf m).symm.mul_right hp).sub_right hn

end
end CatLib.SlTwo.Generic
