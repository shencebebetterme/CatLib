/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:34:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WeightedWords

/-! # The two regular actions on the span of profinite words -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000

variable {A : Type} [Ring A] [Algebra ℂ A] {ρ : FreePair →* A}
    {ℓ p n : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}

def imageAlgebra (ρ : FreePair →* A) : Subalgebra ℂ A := Algebra.adjoin ℂ (range ρ)

namespace Regular

theorem span (ρ : FreePair →* A) :
    (imageAlgebra ρ).toSubmodule = Submodule.span ℂ (range ρ) := by
  rw [imageAlgebra,Algebra.adjoin_eq_span,show range ρ = (MonoidHom.mrange ρ : Set A) from rfl,
    (MonoidHom.mrange ρ).closure_eq]

theorem mem (ρ : FreePair →* A) (g : FreePair) : ρ g ∈ imageAlgebra ρ :=
  Algebra.subset_adjoin (mem_range_self g)

def point (ρ : FreePair →* A) : FreePair →* imageAlgebra ρ :=
  ρ.codRestrict (imageAlgebra ρ) (mem ρ)

def lhs (ρ : FreePair →* A) : Representation ℂ FreePair (imageAlgebra ρ) where
  toFun g := LinearMap.mulLeft ℂ (point ρ g)
  map_one' := by ext x : 1; simp
  map_mul' g h := by ext x : 1; simp

def rhs (ρ : FreePair →* A) : Representation ℂ FreePair (imageAlgebra ρ) where
  toFun g := LinearMap.mulRight ℂ (point ρ g⁻¹)
  map_one' := by ext x : 1; simp
  map_mul' g h := by ext x : 1; simp [mul_assoc]

theorem left_apply (ρ : FreePair →* A) (g : FreePair) (X : imageAlgebra ρ) :
    (lhs ρ g X).val = ρ g * X.val := rfl

theorem right_apply (ρ : FreePair →* A) (g : FreePair) (X : imageAlgebra ρ) :
    (rhs ρ g X).val = X.val * ρ g⁻¹ := rfl

theorem full (S : Submodule ℂ (imageAlgebra ρ)) (h : ∀ g, point ρ g ∈ S) : S = ⊤ := by
  have e : (imageAlgebra ρ).toSubmodule ≤ S.map (imageAlgebra ρ).val.toLinearMap := by
    rw [span]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact ⟨_,h g,rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y,m,t⟩ := e x.property
  exact (show y = x from Subtype.ext t) ▸ m

theorem left_spanning (ρ : FreePair →* A) : Spanning (lhs ρ) 1 := by
  intro S h
  apply full
  intro g
  simpa only [lhs,MonoidHom.coe_mk,OneHom.coe_mk,LinearMap.mulLeft_apply,mul_one] using h g

theorem right_spanning (ρ : FreePair →* A) : Spanning (rhs ρ) 1 := by
  intro S h
  apply full
  intro g
  simpa only [rhs,MonoidHom.coe_mk,OneHom.coe_mk,LinearMap.mulRight_apply,one_mul,inv_inv] using h g⁻¹

theorem left_order {g : FreePair} (h : ρ g^n = 1) : lhs ρ g^n = 1 := by
  rw [← map_pow]
  ext x : 1
  exact Subtype.ext (by rw [left_apply,map_pow,h,one_mul]; rfl)

theorem right_order {g : FreePair} (h : ρ g^n = 1) : rhs ρ g^n = 1 := by
  rw [← map_pow]
  ext x : 1
  have a : ρ (g^n)⁻¹ = 1 := by
    have b := map_mul ρ (g^n)⁻¹ (g^n)
    rw [inv_mul_cancel,map_one,map_pow,h,mul_one] at b
    exact b.symm
  exact Subtype.ext (by rw [right_apply,a,mul_one]; rfl)

variable [FiniteDimensional ℂ A]

theorem of_val {f : FreePair → imageAlgebra ρ}
    (c : PlaceContinuous κ.toRingHom (fun g => (f g).val)) :
    PlaceContinuous κ.toRingHom f := by
  apply PlaceContinuous.of_tests (fun l : Dual ℂ A => l.comp (imageAlgebra ρ).val.toLinearMap)
  · intro z h
    by_contra ne
    obtain ⟨l,d⟩ := Projective.exists_dual_eq_one ℂ (show z.val ≠ 0 from fun e => ne (Subtype.ext e))
    exact zero_ne_one ((h l).symm.trans d)
  exact c

theorem left_continuous (c : PlaceContinuous κ.toRingHom ρ) :
    PlaceContinuous κ.toRingHom (lhs ρ) :=
  .operator fun v => of_val (c.map (LinearMap.mulRight ℂ v.val))

theorem right_continuous (c : PlaceContinuous κ.toRingHom ρ) :
    PlaceContinuous κ.toRingHom (rhs ρ) :=
  .operator fun v => of_val ((c.comp continuous_inv).map (LinearMap.mulLeft ℂ v.val))

theorem generated (c : PlaceContinuous κ.toRingHom ρ) (D : Subalgebra ℂ A)
    (a : ρ first ∈ D) (b : ρ second ∈ D) : imageAlgebra ρ ≤ D := by
  apply Algebra.adjoin_le
  rintro _ ⟨g,rfl⟩
  apply (Submodule.Quotient.mk_eq_zero D.toSubmodule).mp
  refine (c.map D.toSubmodule.mkQ).dense_ext (.const 0) (incl_dense _) ?_ g
  intro x
  apply (Submodule.Quotient.mk_eq_zero D.toSubmodule).mpr
  change ρ (incl _ x) ∈ D
  induction x using FreeGroup.induction_on with
  | one => rw [map_one,map_one]; exact D.one_mem
  | of i => fin_cases i; exacts [a,b]
  | mul x y h k => rw [map_mul,map_mul]; exact D.mul_mem h k
  | inv_of i h =>
    let y := incl _ (FreeGroup.of i)
    let t := LinearMap.mulLeft ℂ (⟨ρ y,h⟩ : D)
    have u : IsUnit (ρ y) := (Group.isUnit y).map ρ
    have e : Injective t := fun _ _ s => Subtype.ext (u.mul_right_inj.mp (congrArg Subtype.val s))
    obtain ⟨z,hz⟩ := LinearMap.surjective_of_injective e 1
    rw [map_inv]
    have d : ρ y * z.val = 1 := congrArg Subtype.val hz
    have m : ρ y⁻¹ = z.val := u.mul_right_inj.mp (by rw [d,← map_mul,mul_inv_cancel,map_one])
    exact m.symm ▸ z.property

end Regular


end CatLib.Frobenius.Growth
