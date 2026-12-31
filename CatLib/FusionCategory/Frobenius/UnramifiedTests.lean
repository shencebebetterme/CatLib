/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:17:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ArcTaylor
public import CatLib.FusionCategory.Frobenius.CurveDenominators
public import CatLib.FusionCategory.Frobenius.ArcUnramified

/-! # Unramifiedness by lifting additive curve tests -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine.Jets
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Polynomial
open scoped nonZeroDivisors
variable {J k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {D : MvPolynomial J k} {H : Subgroup (Deck (MvPolynomial J k))}
local notation "R₀" => MvPolynomial J k
local notation "K₀" => FractionRing R₀
local notation "L₀" => Sep R₀
local notation "S₀" => LiftRing R₀
local notation "inc" => algebraMap R₀ S₀
open External.Companion.Evaluation
variable {w : J → ℕ} {n : ℕ} {b : MvPolynomial J k} {s : LiftRing (MvPolynomial J k)}
    {x : J → AlgebraicClosure k} {P : Polynomial (MvPolynomial J k)}

/-- Over a curve through x the coordinate functions agree with the
specified arcs up to characteristic powers. The chosen parameter has
order one in a field containing the images of the invariant functions. -/
def Test (p n : ℕ) (w : J → ℕ) (b : R₀) (s : S₀) (x : J → AlgebraicClosure k) : Prop :=
  ∃ (E L : Type) (_ : Field E) (_ : Field L) (z : R₀ →+* E) (e : E →+* L) (y : S₀ →+* L)
    (o : OrderAt E) (u : E), y.comp inc = e.comp z ∧ z b ≠ 0 ∧ u ≠ 0 ∧ o.v u = 1 ∧
      Shape p n w z u ∧ Centered x z (valuationRing o).subtype ∧
      ∀ g : Deck R₀, ∃ a, e a = y (g • s) ∧ o.AtLeast 0 a

omit [Fact p.Prime] [CharP k p] in
theorem apply_equation {L : Type} [Field L] (y : S₀ →+* L) (g : Deck R₀)
    (eq : eval₂ inc (s^(p^n)) P = inc b ^ (p^n) * s) :
    eval₂ (y.comp inc) ((y (g • s))^(p^n)) P = y (inc b) ^ (p^n) * y (g • s) := by
  let v := MulSemiringAction.toRingHom (Deck R₀) S₀ g
  have base : v.comp inc = inc := RingHom.ext (deck_base g)
  have h := congrArg (y.comp v) eq
  rw [hom_eval₂,map_pow,map_mul,map_pow,RingHom.comp_assoc,base] at h
  simpa only [RingHom.comp_apply,show v (inc b) = inc b from deck_base g b] using! h

variable [Finite k]

theorem bound_at (test : Test p n w b s x)
    (eq : eval₂ inc (s^(p^n)) P = inc b ^ (p^n) * s) {j : ℕ} (lt : j < p^n) :
    ∃ (L W : Type) (_ : Field L) (_ : CommRing W) (y : S₀ →+* L) (i : W →+* L),
      Centered x (y.comp inc) i ∧ y (inc (b^(p^n))) ≠ 0 ∧ ∀ g : Deck R₀,
        ∃ u, y (g • (numerator p n w inc s P).coeff j) = y (inc (b^(p^n))) * i u := by
  obtain ⟨E,L,_,_,z,e,y,o,u,he,hb,nu,ord,shape,center,all⟩ := test
  have : CharP E p := charP_of_injective_ringHom (z.comp MvPolynomial.C).injective p
  have hy (r) : y (inc r) = e (z r) := RingHom.congr_fun he r
  refine ⟨L,valuationRing o,inferInstance,inferInstance,y,e.comp (valuationRing o).subtype,
    fun a b c h => center a b c (e.injective ?_),?_,fun g => ?_⟩
  · rw [map_mul,← hy,← hy]
    exact h
  · rw [hy,map_pow,map_pow]
    exact pow_ne_zero _ ((map_ne_zero_iff _ e.injective).mpr hb)
  obtain ⟨a,m,ok⟩ := all g
  have q : eval₂ z (a^(p^n)) P = z b ^ (p^n) * a := by
    apply e.injective
    rw [hom_eval₂,map_pow,map_mul,map_pow,← he,← hy,m,apply_equation y g eq]
  obtain ⟨r,hr,er⟩ := shape.bound nu ord P hb ok q lt
  let v := MulSemiringAction.toRingHom (Deck R₀) S₀ g
  have base : v.comp inc = inc := RingHom.ext (deck_base g)
  refine ⟨⟨r,hr⟩,?_⟩
  have f := congrArg e er
  rw [← coeff_map,numerator_map,map_mul,map_pow,m,← he,← hy] at f
  change y (v ((numerator p n w inc s P).coeff j)) = _ * e r
  rw [← coeff_map,← coeff_map,Polynomial.map_map,numerator_map,
    RingHom.comp_assoc,base,hy,map_pow,map_pow]
  rw [hy] at f
  exact f

variable [Finite J] [IsIntegrallyClosed (MvPolynomial J k)]

theorem regular_of_tests
    (test : ∀ (w : J → ℕ) (n : ℕ) (b : R₀) (P : R₀[X]), b ≠ 0 →
      eval₂ inc (s^(p^(n+1))) P = inc b ^ (p^(n+1)) * s →
      ∀ x, MvPolynomial.aeval x D ≠ 0 → Test p (n+1) w b s x) :
    Regular p inc D s := by
  intro w d
  cases d with
  | zero =>
    refine ⟨1,X,one_ne_zero,by simp,fun i _ => ⟨0,(numerator p 0 w inc s X).coeff i,?_⟩⟩
    simp
  | succ n =>
    obtain ⟨b,P,ne,e⟩ := equation p s (n+1)
    refine ⟨b,P,ne,e,fun j hj => LocalBound.clears ?_ (pow_ne_zero _ ne)⟩
    exact fun x hx => bound_at (test w n b P ne e x hx) e hj

theorem unramified_of_tests [H.Normal] (closed : IsClosed (H : Set (Deck R₀)))
    (test : ∀ s, Fixed H s → ∀ (w : J → ℕ) (n : ℕ) (b : R₀) (P : R₀[X]), b ≠ 0 →
      eval₂ inc (s^(p^(n+1))) P = inc b ^ (p^(n+1)) * s →
      ∀ x, MvPolynomial.aeval x D ≠ 0 → Test p (n+1) w b s x) :
    (NormalExtension.generic R₀).inertia D ⊆ (H : Set (Deck R₀)) :=
  inertia_le closed fun s hs => regular_of_tests (test s hs)

end CatLib.Frobenius.External.Companion.Affine.Jets
