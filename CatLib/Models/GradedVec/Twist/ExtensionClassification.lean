/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:07:46 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.MetricExtension

/-! # Lagrangian extensions of the character group and soft third cohomology -/

@[expose] public section
noncomputable section
namespace CatLib
open AbelianThreeCocycle Multiplicative
open scoped Classical
attribute [local instance] rootableByUnitsOfIsAlgClosed
universe u
variable {B k : Type u} [CommGroup B] [Field k] [Finite B] {β γ : B → B → B → kˣ}
namespace LagrangianExtension
variable (X Y : LagrangianExtension k B) [IsAlgClosed k] [CharZero k]

/-- The descended crossings send a point of the metric group to a
central degree with its projective character. -/
theorem equivalent_extension (h : IsAssociatorCocycle β) (n : IsNormalizedAssociator β)
    (s : IsSoft β) (t : QuotientTwist X.p X.form.q β) :
    X.Equivalent (CentralLine.extension h n s) := by
  obtain ⟨d,v,a⟩ := t.crossing
  have law (x : X.E) (b c : B) :
      d x b * d x c = doubleTheta β (X.p x) b c * d x (b*c) := by
    obtain ⟨y,rfl⟩ := X.surjective b
    obtain ⟨z,rfl⟩ := X.surjective c
    have e := v.hexagon_right x y z
    rw [map_mul] at e
    rw [doubleTheta,rightConjugation_of_commute (mul_comm (X.p x) (X.p y * X.p z)),
      rightConjugation_of_commute (mul_comm (X.p x) (X.p y))]
    apply Additive.ofMul.injective
    replace e := congrArg Additive.ofMul e
    simp only [ofMul_mul,ofMul_div] at e ⊢
    linear_combination (norm := abel) -e
  let f (x : X.E) : CentralLine h := ⟨X.p x,d x,fun b => mul_comm _ b,law x⟩
  have prod (x y : X.E) : f (x*y) = f x * f y := by
    refine CentralLine.ext ((X.p.map_mul x y).trans (CentralLine.z_mul (f x) (f y)).symm) ?_
    funext b
    obtain ⟨z,rfl⟩ := X.surjective b
    rw [CentralLine.c_mul]
    change d (x*y) (X.p z) = conjugationCochain β (X.p z) (X.p x) (X.p y) * _
    rw [conjugationCochain,rightConjugation_of_commute (mul_comm (X.p x) (X.p z)),
      rightConjugation_of_commute (mul_comm (X.p y) (X.p z))]
    have e := v.hexagon_left x y z
    apply Additive.ofMul.injective
    replace e := congrArg Additive.ofMul e
    simp only [f,ofMul_mul,ofMul_div,ofMul_inv] at e ⊢
    linear_combination (norm := abel) e
  let F := MonoidHom.mk' f prod
  have eq (x : X.E) : (CentralLine.form h).q (F x) = X.form.q x := a x
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_one F).mpr
    intro x hx
    apply X.metric
    intro y
    rw [polarization,← eq,← eq,← eq,map_mul,hx,one_mul,
      show (CentralLine.form h).q 1 = 1 from diagonal_one (CentralLine.laws h),one_mul,div_self']
  have bij := (Nat.bijective_iff_injective_and_card F).mpr
    ⟨inj,X.size.trans (CentralLine.size h s).symm⟩
  exact ⟨MulEquiv.ofBijective F bij,fun _ => rfl,eq⟩

/-- The soft class separates isometry classes of extensions over B. -/
theorem invariant_iff : X.invariant = Y.invariant ↔ X.Equivalent Y := by
  refine ⟨fun e => ?_,X.invariant_congr Y⟩
  have h := X.realizes.cocycle
  have n := X.realizes.normalized
  have s := X.realizes.soft X.surjective
  have t := Y.change_twist Y.realizes h n (congrArg (fun a => a.val.toAdd) e)
  exact X.trans _ (X.equivalent_extension h n s X.realizes)
    (Y.symm _ (Y.equivalent_extension h n s t))

theorem toSoft_surjective : Function.Surjective (toSoft k B) := by
  intro a
  obtain ⟨ω,h,e⟩ := exists_associatorCocycle_of_class a.val.toAdd
  obtain ⟨β,g,n,t⟩ := h.exists_normalized
  have v : ofAdd g.cohomologyClass = a.val :=
    congrArg ofAdd (((h.cohomologyClass_eq_iff g).mpr t).symm.trans e)
  have s : IsSoft β := (ScalarH3.mem_soft g).mp (by rw [v]; exact a.property)
  let T := CentralLine.extension g n s
  exact ⟨T.classOf,Subtype.ext ((T.invariant_eq (CentralLine.realizes g n s)).trans v)⟩

/-- Marking the quotient B is dual to marking its character group in the kernel. -/
def classification (k B : Type u) [Field k] [CommGroup B] [Finite B] [IsAlgClosed k] [CharZero k] :
    Classes k B ≃ ScalarH3.soft B kˣ :=
  Equiv.ofBijective (toSoft k B) ⟨by
    intro x y
    induction x using Quotient.inductionOn with
    | _ X =>
      induction y using Quotient.inductionOn with
      | _ Y => exact fun e => Quotient.sound ((X.invariant_iff Y).mp e),toSoft_surjective⟩

instance : CommGroup (Classes k B) := (classification k B).commGroup

def softEquiv (k B : Type u) [Field k] [CommGroup B] [Finite B] [IsAlgClosed k] [CharZero k] :
    Classes k B ≃* ScalarH3.soft B kˣ := (classification k B).mulEquiv

end LagrangianExtension
end CatLib
