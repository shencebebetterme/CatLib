/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:09:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.InertiaPrimitive
public import CatLib.FusionCategory.Frobenius.FourMarks
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Detecting a four-point class by its endpoint primitives

An interval integral is determined by the class up to a sum of
inertia-fixed vectors. The natural linear injection below records
exactly this ambiguity. It need not be surjective.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Sphere.Four
open groupCohomology Boundary TwistQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {r : ℕ} (A : Rep.{0} ℂ (Ordered r 4))


/-- Changes of endpoint primitives. -/
def ambiguity : Submodule ℂ A :=
  LinearMap.ker (A.ρ (zero r) - 1) ⊔ LinearMap.ker (A.ρ (one r) - 1)

def gap : cocycles₁ A →ₗ[ℂ] A where
  toFun b := primitive b r (zero r) - primitive b r (one r)
  map_add' b c := by
    have add (g) : (b + c : cocycles₁ A) g = b g + c g := rfl
    simp only [primitive,add,Finset.sum_add_distrib,neg_add,smul_add]
    abel
  map_smul' x b := by
    have sm (g) : (x • b : cocycles₁ A) g = x • b g := rfl
    simp only [primitive,sm,← Finset.smul_sum,
      ← smul_neg,RingHom.id_apply,smul_sub,smul_comm (r : ℂ)⁻¹ x]

theorem gap_eq (b : cocycles₁ A) :
    gap A b = primitive b r (zero r) - primitive b r (one r) := rfl

theorem gap_annihilates (hr : 0 < r) (b : cocycles₁ A) (ℓ : A →ₗ[ℂ] ℂ)
    (left : ∀ v, ℓ (A.ρ (zero r) v) = ℓ v) (right : ∀ v, ℓ (A.ρ (one r) v) = ℓ v) :
    ℓ (gap A b) = 0 := by
  rw [gap_eq,map_sub,primitive_annihilates b hr (pair_period r _) ℓ left,
    primitive_annihilates b hr (pair_period r _) ℓ right,sub_self]

theorem gap_criterion (hr : 0 < r) (b : cocycles₁ A) :
    H1π A b = 0 ↔ gap A b ∈ ambiguity A := by
  let z := primitive b r (zero r)
  let w := primitive b r (one r)
  have hz : A.ρ (zero r) z - z = b (zero r) := primitive_eq b hr (pair_period r _)
  have hw : A.ρ (one r) w - w = b (one r) := primitive_eq b hr (pair_period r _)
  rw [ambiguity,Submodule.mem_sup]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := (H1π_eq_zero_iff b).mp h
    have h' (g) : A.ρ g x - x = b g := congrFun hx g
    refine ⟨z - x,?_,x - w,?_,sub_add_sub_cancel _ _ _⟩
    · change A.ρ (zero r) (z - x) - (z - x) = 0
      rw [map_sub,sub_sub_sub_comm,hz,h',sub_self]
    · change A.ρ (one r) (x - w) - (x - w) = 0
      rw [map_sub,sub_sub_sub_comm,h',hw,sub_self]
  · rintro ⟨u,hu,v,hv,e⟩
    have hu' : A.ρ (zero r) u = u := sub_eq_zero.mp hu
    have hv' : A.ρ (one r) v = v := sub_eq_zero.mp hv
    have he : z - u = w + v := by
      change u + v = z - w at e
      rw [← sub_add_cancel z w,← e]
      abel
    apply coboundary_on_generators b (z-u) _ (generate r)
    rintro _ (rfl|rfl|h)
    · rw [map_sub,hu',sub_sub_sub_cancel_right,hz]
    · rw [he,map_add,hv',add_sub_add_right_eq_sub,hw]
    · exact h.elim

/-- The quotient-valued interval map, with injectivity included. -/
theorem interval_embedding (hr : 0 < r) :
    ∃ e : H1 A →ₗ[ℂ] (A ⧸ ambiguity A), Function.Injective e ∧
      ∀ b : cocycles₁ A, e (H1π A b) = (ambiguity A).mkQ (gap A b) := by
  let p := (H1π A).hom
  have surj : Function.Surjective p := by
    intro x
    exact H1_induction_on x (fun b => ⟨b,rfl⟩)
  let q := (ambiguity A).mkQ.comp (gap A)
  have same (b : cocycles₁ A) : p b = 0 ↔ q b = 0 :=
    (gap_criterion A hr b).trans (Submodule.Quotient.mk_eq_zero _).symm
  let e := p.liftOfSurjective surj ⟨q,fun b h => (same b).mp h⟩
  have he (b : cocycles₁ A) : e (p b) = q b := LinearMap.equivOfSurjective_apply _ _
  refine ⟨e,LinearMap.ker_eq_bot.mp ?_,he⟩
  apply bot_unique
  intro x hx
  obtain ⟨b,rfl⟩ := surj x
  exact (Submodule.mem_bot ℂ).mpr ((same b).mpr ((he b).symm.trans hx))

end CatLib.Frobenius.Sphere.Four
