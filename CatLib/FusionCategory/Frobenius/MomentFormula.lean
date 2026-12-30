/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 03:33:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiberFixed
public import CatLib.FusionCategory.Frobenius.LeadingTerms

/-! # Recovering the leading roots on invariants by point sums

The same additive map from point moments to sequences can be used at
both coefficient places. Along a fibration apply the fiber calculation
before the base calculation. The terms from first cohomology of the
fiber fall strictly below the desired radius.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {M B Q A U V K : Type} [Group M] [Group B] [Group Q] [Group A] [Group U]
  [TopologicalSpace M] [TopologicalSpace B] [TopologicalSpace Q]
  [TopologicalSpace A] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
  {i : M →* B} {q : B →* Q} {j : B →* A} {k : Q →* U} {p : A →* U}
  {ρ : Representation ℂ A V}

variable {D : Set (A × ℕ)} {E : Set (U × ℕ)} {a : A} {R : ℝ} {n : ℕ}

def pointMoments (D : Set (A × ℕ)) (ρ : Representation ℂ A V) : D → ℕ+ → ℂ :=
  fun x m => character ρ (x.val.1 ^ m.val)

abbrev PointSumMap (D : Set (A × ℕ)) := (D → ℕ+ → ℂ) →+ (ℕ+ → ℂ)

def atPoint (x : D) : PointSumMap D where
  toFun f := f x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem middleRadius_lt_one (h : 1 < n) : middleRadius n < 1 :=
  inv_lt_one_of_one_lt₀ ((Real.lt_sqrt zero_le_one).mpr (by rw [one_pow]; exact_mod_cast h))

theorem scaled_bound (h : 0 < n) (hr : 0 < R) {z : ℂ} {d : ℕ}
    (b : (n : ℝ)^d * ‖z‖^2 ≤ (R^d)^2) :
    ‖z‖ ≤ (R * middleRadius n)^d := by
  have e : (Real.sqrt n ^ d)^2 = (n : ℝ)^d := by
    rw [← pow_mul,mul_comm d,pow_mul,Real.sq_sqrt (by positivity)]
  rw [← e,← mul_pow] at b
  have u : Real.sqrt n ^ d * ‖z‖ ≤ R^d := le_of_sq_le_sq b (by positivity)
  rw [middleRadius,mul_pow,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact u

variable [T2Space A] [IsTopologicalGroup A] [CompactSpace B]
  {T : PointSumMap D} {L : Type} [NormedField L] {ι : ℂ →+* L}

namespace NormalInclusion
variable (N : NormalInclusion j)

def Recovers (κ : ℂ →+* K) (T : PointSumMap D) (a : A) : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ A V}, PlaceContinuous κ ρ → ∀ {r : ℝ}, 0 < r → BoundedOver D ρ r →
    LeadingTerms r (N.invariantRoots ρ a) (T (pointMoments D ρ))

theorem recovers_point [Subsingleton B] (κ : ℂ →+* K) (m : (a,1) ∈ D) :
    N.Recovers κ (atPoint (D := D) ⟨(a,1),m⟩) a := by
  intro V _ _ _ ρ _ r _ b
  rw [N.trivial_roots]
  refine LeadingTerms.single (zero_not_root ((Group.isUnit a).map ρ))
    (fun z hz => by simpa only [pow_one] using b a 1 m z hz) ?_
  intro n
  change LinearMap.trace ℂ V (ρ (a ^ n.val)) = _
  rw [map_pow ρ,power_trace_roots]
  rfl

theorem Recovers.compares (h : N.Recovers κ T a) (g : N.Recovers ι T a) (hr : 0 < R) :
    N.ComparesInvariants κ ι D a R := by
  intro V W _ _ _ _ _ _ ρ τ c d x y e
  have eq : pointMoments D ρ = pointMoments D τ :=
    funext fun u => funext fun n => e.powers u.property n.val
  have m := h c hr x
  rw [eq] at m
  exact m.compare (g d hr y)

end NormalInclusion

namespace FiberSequence
variable (S : FiberSequence j k i q p) [T2Space U] [IsTopologicalGroup U] [CompactSpace Q]
  [CompactSpace M] [CompactSpace A] [FiniteDimensional ℂ V]
  {P : PointSumMap E} {F : (D → ℕ+ → ℂ) →+ (E → ℕ+ → ℂ)}

theorem recover_step (base : S.base.Recovers κ P (p a))
    (c : PlaceContinuous κ ρ) (hr : 0 < R) (hn : 1 < n)
    [FiniteDimensional ℂ (adicCocycles κ (pull ρ (j.comp i)))]
    [FiniteDimensional ℂ (adicH1 κ (pull ρ (j.comp i)))]
    (b : BoundedOver E (S.directZero ρ) R)
    (w : BoundedOver E (S.directOne c) (R * middleRadius n))
    (calcFiber : F (pointMoments D ρ) =
      pointMoments E (S.directZero ρ) - pointMoments E (S.directOne c)) :
    LeadingTerms R (S.total.invariantRoots ρ a) (P.comp F (pointMoments D ρ)) := by
  rw [S.fixed_roots,AddMonoidHom.comp_apply,calcFiber,map_sub]
  have pos := middleRadius_pos (Nat.zero_lt_of_lt hn)
  exact (base (S.continuous_zero c) hr b).sub
    (base (S.continuous_one c) (mul_pos hr pos) w)
    (mul_lt_of_lt_one_right hr (middleRadius_lt_one hn))

end FiberSequence

end CatLib.Frobenius.External.Companion
