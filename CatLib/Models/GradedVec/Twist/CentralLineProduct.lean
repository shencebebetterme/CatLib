/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:10:31 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.ExtensionClassification
public import CatLib.GroupTheory.LagrangianPairing

/-! # Orthogonal contraction and multiplication of soft associators -/

@[expose] public section
noncomputable section
namespace CatLib
open AbelianThreeCocycle Multiplicative
open scoped Classical
attribute [local instance] rootableByUnitsOfIsAlgClosed
universe u
variable {B k : Type u} [CommGroup B] [Field k] [Finite B] {β γ : B → B → B → kˣ}
namespace CentralLine
variable {h : IsAssociatorCocycle β} {g : IsAssociatorCocycle γ}

omit [Finite B] in
theorem theta_product (a b c : B) :
    doubleTheta (β*γ) a b c = doubleTheta β a b c * doubleTheta γ a b c := by
  apply Additive.ofMul.injective
  simp only [doubleTheta,Pi.mul_apply,ofMul_mul,ofMul_div]
  abel

/-- Pointwise multiplication over a common degree combines two twists. -/
def combine (P : CentralLine h) (Q : CentralLine g) (e : P.z = Q.z) : CentralLine (h.mul g) where
  z := P.z
  c x := P.c x * Q.c x
  central := P.central
  law x y := by
    rw [mul_mul_mul_comm,P.law,Q.law,theta_product,e,mul_mul_mul_comm]

omit [Finite B] in
theorem combine_mul (P R : CentralLine h) (Q S : CentralLine g) (e : P.z = Q.z) (d : R.z = S.z) :
    combine (P*R) (Q*S) (by rw [z_mul,z_mul,e,d]) = combine P Q e * combine R S d := by
  refine CentralLine.ext ((P.z_mul R).trans ((combine P Q e).z_mul (combine R S d)).symm) ?_
  funext x
  rw [c_mul]
  change (P*R).c x * (Q*S).c x = conjugationCochain (β*γ) x P.z R.z *
    (P.c x * Q.c x * (R.c x * S.c x))
  rw [c_mul,c_mul,e,d]
  apply Additive.ofMul.injective
  simp only [conjugationCochain,Pi.mul_apply,ofMul_mul,ofMul_div]
  abel

omit [Finite B] in
theorem combine_surjective (s : IsSoft β) (T : CentralLine (h.mul g)) :
    ∃ (P : CentralLine h) (Q : CentralLine g) (e : P.z = Q.z), combine P Q e = T := by
  obtain ⟨c,t⟩ := s T.z
  let P : CentralLine h := ⟨T.z,c,T.central,t⟩
  let Q : CentralLine g := ⟨T.z,fun x => T.c x / c x,T.central,by
    intro x y
    rw [div_mul_div_comm,T.law,t,theta_product]
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_div]
    abel⟩
  exact ⟨P,Q,rfl,CentralLine.ext rfl (funext fun x => mul_div_cancel (c x) (T.c x))⟩

end CentralLine
namespace LagrangianExtension
open CentralLine
variable (X Y : LagrangianExtension k B) [IsAlgClosed k] [CharZero k]

omit [IsAlgClosed k] [CharZero k] in
theorem toProduct {h : IsAssociatorCocycle β} {g : IsAssociatorCocycle γ}
    (s : IsSoft β) (i : X.E ≃* CentralLine h) (j : Y.E ≃* CentralLine g)
    (p : ∀ x, (i x).z = X.p x) (r : ∀ y, (j y).z = Y.p y)
    (q : ∀ x, (i x).c (i x).z = X.form.q x) (t : ∀ y, (j y).c (j y).z = Y.form.q y) :
    ∃ F : X.fiber Y →* CentralLine (h.mul g), Function.Surjective F ∧
      (∀ x, (F x).z = X.p x.val.1) ∧ (∀ x, (F x).c (F x).z =
        X.form.q x.val.1 * Y.form.q x.val.2) := by
  have d (x : X.fiber Y) : (i x.val.1).z = (j x.val.2).z :=
    (p _).trans (Eq.trans x.property (r _).symm)
  let f (x : X.fiber Y) := combine (i x.val.1) (j x.val.2) (d x)
  have m (x y : X.fiber Y) : f (x*y) = f x * f y := by
    unfold f
    simp only [Subgroup.coe_mul,Prod.fst_mul,Prod.snd_mul,map_mul]
    exact combine_mul _ _ _ _ (d x) (d y)
  refine ⟨MonoidHom.mk' f m,?_,fun x => p _,fun x => ?_⟩
  · intro T
    obtain ⟨P,Q,e,eT⟩ := combine_surjective (h := h) (g := g) s T
    obtain ⟨x,hx⟩ := i.surjective P
    obtain ⟨y,hy⟩ := j.surjective Q
    have dxy : X.p x = Y.p y := by rw [← p,← r,hx,hy,e]
    refine ⟨⟨(x,y),dxy⟩,?_⟩
    change combine (i x) (j y) ((p x).trans (dxy.trans (r y).symm)) = T
    simp only [hx,hy]
    exact eT
  · change (i x.val.1).c (i x.val.1).z * (j x.val.2).c (i x.val.1).z = _
    rw [q,d x,t]

/-- The group law induced by soft cohomology agrees with isotropic
contraction of the anti-diagonal in the orthogonal direct product. -/
theorem contraction :
    ∃ (Z : LagrangianExtension k B) (F : X.fiber Y →* Z.E),
      Function.Surjective F ∧ F.ker = (X.anti Y).range ∧
      (∀ x, Z.p (F x) = X.p x.val.1) ∧
      (∀ x, Z.form.q (F x) = X.form.q x.val.1 * Y.form.q x.val.2) ∧
      Z.classOf = X.classOf * Y.classOf := by
  let h := X.realizes.cocycle
  let g := Y.realizes.cocycle
  have s := X.realizes.soft X.surjective
  have t := Y.realizes.soft Y.surjective
  obtain ⟨i,p,q⟩ := X.equivalent_extension h X.realizes.normalized s X.realizes
  obtain ⟨j,r,u⟩ := Y.equivalent_extension g Y.realizes.normalized t Y.realizes
  obtain ⟨F,sur,deg,val⟩ := X.toProduct Y (h := h) (g := g) s i j p r q u
  have n : IsNormalizedAssociator (X.twist * Y.twist) := by
    have a := X.realizes.normalized
    have b := Y.realizes.normalized
    constructor <;> intros <;> simp [a.left,a.middle,a.right,b.left,b.middle,b.right]
  have w : IsSoft (X.twist * Y.twist) := by
    intro z
    obtain ⟨a,ha⟩ := s z
    obtain ⟨b,hb⟩ := t z
    exact ⟨fun x => a x * b x,fun x y => by
      rw [mul_mul_mul_comm,ha,hb,theta_product,mul_mul_mul_comm]⟩
  let Z := extension (h.mul g) n w
  refine ⟨Z,F,sur,X.contraction_kernel Y Z F sur deg val,deg,val,?_⟩
  apply (softEquiv k B).injective
  rw [map_mul]
  apply Subtype.ext
  exact (Z.invariant_eq (CentralLine.realizes (h.mul g) n w)).trans
    (congrArg ofAdd (h.cohomologyClass_mul_pair g))

end LagrangianExtension
end CatLib
