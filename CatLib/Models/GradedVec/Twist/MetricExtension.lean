/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:06:54 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.PointedCenter
public import CatLib.GroupTheory.LagrangianExtension

/-! # The Lagrangian extension of a pointed twisted center -/

@[expose] public section
noncomputable section
namespace CatLib
open AbelianThreeCocycle Multiplicative
open scoped Classical
attribute [local instance] rootableByUnitsOfIsAlgClosed
universe u
variable {B k : Type u} [CommGroup B] [Field k] [Finite B] {β γ : B → B → B → kˣ}
namespace CentralLine
variable (h : IsAssociatorCocycle β)

omit [Finite B] in
theorem laws : Laws (fun P Q R : CentralLine h => β P.z Q.z R.z) (fun P Q => P.c Q.z) := by
  refine ⟨h.comap (degree h),?_,?_⟩
  · intro P Q R
    have t := P.law Q.z R.z
    rw [doubleTheta,rightConjugation_of_commute (P.central _),
      rightConjugation_of_commute (P.central _)] at t
    rw [z_mul]
    apply Additive.ofMul.injective
    replace t := congrArg Additive.ofMul t
    simp only [ofMul_mul,ofMul_div] at t ⊢
    linear_combination (norm := abel) -t
  · intro P Q R
    rw [c_mul,conjugationCochain,rightConjugation_of_commute (P.central _),
      rightConjugation_of_commute (Q.central _)]
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_inv,ofMul_div]
    abel

omit [Finite B] in
theorem surjective (s : IsSoft β) : Function.Surjective (degree h) :=
  MonoidHom.range_eq_top.mp ((full_range_iff h).mpr ⟨inferInstance,s⟩)

omit [Finite B] in
theorem at_one (n : IsNormalizedAssociator β) (P : CentralLine h) : P.c 1 = 1 :=
  QuotientTwist.crossing_one (p := degree h) (d := c) (laws h) n P

variable [IsAlgClosed k] [CharZero k]

instance : Finite (CentralLine h) := by
  apply Nat.finite_of_card_ne_zero
  intro e
  have t := card_units_mul_index h
  rw [← Nat.card_congr (equiv h),e,zero_mul] at t
  exact (pow_ne_zero 2 Nat.card_pos.ne') t.symm

theorem size (s : IsSoft β) : Nat.card (CentralLine h) = Nat.card B ^ 2 := by
  rw [Nat.card_congr (equiv h),card_units,(full_range_iff h).mpr ⟨inferInstance,s⟩,
    Subgroup.card_top,CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity,pow_two]

def form : PreMetricForm k (CentralLine h) := (laws h).preMetricForm

theorem polar (P Q : CentralLine h) : polarization (form h).q P Q = P.c Q.z * Q.c P.z := by
  change (P*Q).c (P*Q).z / (P.c P.z * Q.c Q.z) = _
  rw [diagonal_mul (laws h),mul_div_cancel_left]

theorem metric (n : IsNormalizedAssociator β) (s : IsSoft β) : (form h).IsMetric := by
  intro P e
  simp only [polar] at e
  have hz : P.z = 1 := by
    apply (CommGroup.forall_apply_eq_apply_iff B (M := k)).mp
    intro χ
    let T : CentralLine h := ⟨1,χ,fun x => mul_comm _ _,fun x y => by
      simp [doubleTheta,n.left,n.right,n.middle]⟩
    have t : P.c 1 * χ P.z = 1 := e T
    rw [χ.map_one]
    simpa only [at_one h n,one_mul] using t
  refine CentralLine.ext (hz.trans (z_one h).symm) ?_
  funext x
  obtain ⟨Q,rfl⟩ := surjective h s x
  change P.c Q.z = (1 : CentralLine h).c Q.z
  have a := e Q
  have b := polar h 1 Q
  rw [hz,at_one h n,mul_one] at a
  rw [z_one,at_one h n,mul_one] at b
  rw [a,← b,polarization,one_mul,show (form h).q 1 = 1 from diagonal_one (laws h),one_mul,
    div_self']

/-- The central lines carry the quadratic form q(z,c) = c(z). -/
def extension (n : IsNormalizedAssociator β) (s : IsSoft β) : LagrangianExtension k B where
  E := CentralLine h
  form := form h
  metric := metric h n s
  p := degree h
  surjective := surjective h s
  isotropic P hp := by
    change P.c P.z = 1
    rw [show P.z = 1 from hp,at_one h n]
  size := size h s

theorem realizes (n : IsNormalizedAssociator β) (s : IsSoft β) :
    QuotientTwist (extension h n s).p (extension h n s).form.q β :=
  ⟨h,n,c,laws h,fun _ => rfl⟩

end CentralLine
end CatLib
