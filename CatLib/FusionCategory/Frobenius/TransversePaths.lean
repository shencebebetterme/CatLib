/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 14:41:33 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GenericCircles

/-! # Detecting ramification at a coordinate divisor by transverse paths -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed.Loops

open Filter Topology Shrinking
open scoped unitInterval
variable {α β : Type} {v : Filter α} {u : Ultrafilter β}
open MvPolynomial
variable {J Z T : Type} [TopologicalSpace Z] [CommRing T]
    {U : Ultrafilter α} {q : T →+* C(Z,ℂ)} {r : MvPolynomial J ℂ →+* T}
    {d : α → J → ℂ} {γ : α → β → C(I,Z)} {i : J} {m : ℕ}

theorem germ_unit {A : Type} [CommRing A] {f : α → A} (h : ∀ᶠ i in v, IsUnit (f i)) :
    IsUnit (Germ.coeRingHom v f) := by
  let g (i) := if h : IsUnit (f i) then (h.unit⁻¹).val else 0
  refine IsUnit.of_mul_eq_one (Germ.coeRingHom v g) (Germ.coe_eq.mpr ?_)
  filter_upwards [h] with i hi
  change f i * g i = 1
  rw [show g i = (hi.unit⁻¹).val from dite_eq_left hi]
  exact hi.unit.val_inv

theorem Winds.unit {z : Samples v u} (h : Winds z m) : IsUnit z := by
  obtain ⟨f,rfl⟩ := germ_surj _ z
  apply germ_unit
  filter_upwards [Germ.liftPred_coe.mp h] with i hi
  obtain ⟨g,e⟩ := germ_surj _ (f i)
  rw [← e] at hi ⊢
  apply germ_unit
  filter_upwards [Germ.liftPred_coe.mp hi] with j hj
  have n : ∀ t, g j t ≠ 0 := hj.1
  exact IsUnit.of_mul_eq_one (⟨fun t => (g j t)⁻¹,(g j).continuous.inv₀ n⟩ : C(I,ℂ))
    (ContinuousMap.ext fun t => mul_inv_cancel₀ (n t))

structure Sweep (U : Ultrafilter α) (u : Ultrafilter β) (q : T →+* C(Z,ℂ))
    (r : MvPolynomial J ℂ →+* T) (d : α → J → ℂ) (γ : α → β → C(I,Z)) (i : J) (m : ℕ) :
    Prop where
  generic : Generic (U : Filter α) d
  const : ∀ c, q (r (C c)) = ContinuousMap.const Z c
  limit : ∀ a j, HasLimit (curve u fun l => (q (r (X j))).comp (γ a l)) (erase i (d a) j)
  winds : ∀ a, ∀ᶠ l in (u : Filter β), Winding ((q (r (X i))).comp (γ a l)) m

namespace Sweep
variable (S : Sweep U u q r d γ i m)
include S

theorem at_polynomial (a : α) (b : MvPolynomial J ℂ) :
    HasLimit (curve u fun l => (q (r b)).comp (γ a l)) (eval (erase i (d a)) b) := by
  let j := (curve u).comp ((RingHom.pi fun l =>
    (ContinuousMap.compRightAlgHom ℂ ℂ (γ a l)).toRingHom).comp (q.comp r))
  change HasLimit (j b) _
  induction b using MvPolynomial.induction_on with
  | C c =>
    rw [eval_C]
    change HasLimit (curve u fun l => (q (r (C c))).comp (γ a l)) _
    rw [S.const]
    exact HasLimit.const _
  | add b c h t => rw [map_add,map_add]; exact h.add t
  | mul_X b t h => rw [map_mul,map_mul,eval_X]; exact h.mul (S.limit a t)

theorem leading (b : MvPolynomial J ℂ) (n : ¬ X i ∣ b) :
    Leading (observe (U : Filter α) u q γ (r b)) := by
  rw [observe_apply]
  apply Germ.liftPred_coe.mpr
  filter_upwards [S.generic.erased i n] with a h
  exact ⟨_,h,S.at_polynomial a b⟩

theorem turn : Winds (observe (U : Filter α) u q γ (r (X i))) m := by
  rw [observe_apply]
  apply Germ.liftPred_coe.mpr
  exact Eventually.of_forall fun a => Germ.liftPred_coe.mpr (S.winds a)

theorem units (b : MvPolynomial J ℂ) (ne : b ≠ 0) :
    IsUnit (observe (U : Filter α) u q γ (r b)) := by
  have p : Prime (X i : MvPolynomial J ℂ) := X_prime
  obtain ⟨c,e,h⟩ := (p.finiteMultiplicity_iff_ne_zero.mpr ne).exists_eq_pow_mul_and_not_dvd
  rw [e,map_mul,map_pow,map_mul,map_pow]
  exact (S.turn.unit.pow _).mul (S.leading c h).unit

variable {N G : Type} [Field N] [Group G] [Algebra ℂ N] {z : J → N}
    {j : T →+* N} {φ : N →+* Samples (U : Filter α) u}
    (ar : ∀ b, j (r b) = aeval z b)

include ar in
theorem transverse (ext : ∀ a, φ (j a) = observe (U : Filter α) u q γ a) :
    Transverse φ z (X i) m := by
  constructor
  · rw [← ar,ext]; exact S.turn
  · rw [← ar,ext,observe_apply]
    apply Germ.liftPred_coe.mpr
    exact Eventually.of_forall fun a => by simpa [erase] using S.limit a i
  · intro b
    rw [ring,Subring.mem_comap,← ar,ext,observe_apply]
    exact (often_mem _).mpr (Eventually.of_forall fun a => limits_iff.mpr ⟨_,S.at_polynomial a b⟩)
  intro b n
  rw [← ar,ext]
  exact S.leading b n

include ar in
theorem valuation [Finite G] (fr : Fractions j) (inj : Injective j)
    {ρ : G →* RingAut N} (gal : Over ρ (IntermediateField.adjoin ℂ (range z)))
    (action : G →* RingAut T) (equiv : ∀ g x, ρ g (j x) = j (action g x))
    (ind : AlgebraicIndependent ℂ z) {y : N} (root : y ^ m = z i)
    (H : Subgroup G) (fixed : y ∈ invariants (ρ.comp H.subtype))
    (closed : ∀ᶠ a in (U : Filter α), ∀ᶠ l in (u : Filter β), γ a l 0 = γ a l 1) :
    ∃ W, Divisor z (X i : MvPolynomial J ℂ) W ∧ Distinct (ρ.comp H.subtype) W := by
  obtain ⟨φ,ext⟩ := fr.generic inj gal action equiv r ar S.units
  obtain ⟨W,c⟩ := center φ
  have P := S.transverse ar ext
  exact ⟨W,P.divisor c X_prime,P.distinct c X_prime gal ind (y := y) (by rw [root,aeval_X])
    H fixed (loop_of_closed fr ext closed)⟩

end Sweep

end Mixed.Loops

end CatLib.Frobenius.External.Companion.Specialization
