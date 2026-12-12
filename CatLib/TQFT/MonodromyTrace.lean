module

public import CatLib.TQFT.FiniteGauge
public import CatLib.TQFT.Monodromy
public import CatLib.TQFT.TwistedBurnside
public import Mathlib.RepresentationTheory.Basic

/-!
# Monodromy and the mapping-torus trace in finite gauge theory

An automorphism `e` of a surface group `Γ` acts on states by
`(U(e) f)([ρ]) = f([ρ ∘ e])`. Inner automorphisms act trivially.
The trace counts flat fields on the group with stable letter `t`
and relation `t a t⁻¹ = e(a)`. The topological corollary takes the
fundamental group identification as input. The untwisted product case
is constructed from the topology in `FiniteGauge.trace_identity`.

Compare Freed–Quinn, *Chern–Simons Theory with Finite Gauge Group*, §2,
and the trace axiom in Atiyah, *Topological quantum field theories*.
-/

@[expose] public section
noncomputable section
namespace CatLib.TQFT.FiniteGauge
attribute [local instance] conjugation

variable (k : Type*) [CommSemiring k] {Γ : Type*} [Group Γ] (G : Type*) [Group G]

/-- Precomposition with `e` permutes the based fields, `ρ ↦ ρ ∘ e`. -/
def precompose (e : MulAut Γ) : Equiv.Perm (Γ →* G) :=
  e.symm.monoidHomCongrLeftEquiv

theorem precompose_conj (e : MulAut Γ) (g : G) (ρ : Γ →* G) :
    precompose G e (g • ρ) = g • precompose G e ρ := rfl

/-- The representation of automorphisms on functions on unbased fields.
The two pullbacks make this a left action, `U(e d) = U(e) U(d)`. -/
def stateRepresentation (Γ : Type*) [Group Γ] : Representation k (MulAut Γ) (States k Γ G) where
  toFun e := LinearMap.funLeft k k (induced G (precompose G e) (precompose_conj G e))
  map_one' := by
    ext f q
    induction q using Quotient.inductionOn with
    | _ ρ => rfl
  map_mul' e d := by
    ext f q
    induction q using Quotient.inductionOn with
    | _ ρ => rfl

theorem stateRepresentation_apply (e : MulAut Γ) (f : States k Γ G) (ρ : Γ →* G) :
    stateRepresentation k G Γ e f (Quotient.mk _ ρ) =
      f (Quotient.mk _ (ρ.comp e.toMonoidHom)) := rfl

/-- Changes of the basepoint path are invisible on states, `U(conj a) = 1`. -/
theorem stateRepresentation_inner (a : Γ) :
    stateRepresentation k G Γ (MulAut.conj a) = 1 := by
  ext f q
  induction q using Quotient.inductionOn with
  | _ ρ =>
    rw [stateRepresentation_apply]
    apply congrArg f
    apply Quotient.sound
    refine ⟨ρ a, ?_⟩
    ext x
    change ρ a * ρ x * (ρ a)⁻¹ = ρ (a * x * a⁻¹)
    simp

/-- Naturality in the outer automorphism, `U(conj a * e) = U(e)`. -/
theorem stateRepresentation_conj_mul (e : MulAut Γ) (a : Γ) :
    stateRepresentation k G Γ (MulAut.conj a * e) = stateRepresentation k G Γ e := by
  rw [map_mul, stateRepresentation_inner, one_mul]

/-- The trace formula without division works over any commutative semiring,
even in characteristic dividing the gauge group order. -/
theorem monodromy_trace_mul (e : MulAut Γ) [Finite (Γ →* G)] :
    LinearMap.trace k _ (stateRepresentation k G Γ e) * (Nat.card G : k) =
      (Nat.card (monodromyGroup e →* G) : k) := by
  rw [Nat.card_congr (monodromyHolonomy G e)]
  exact twistedBurnside_trace G (precompose G e) (precompose_conj G e) k

variable [Finite G]

/-- The finite gauge count of `Γ ⋊ₑ ℤ` equals the trace on actual states. -/
theorem monodromy_trace (e : MulAut Γ) [Finite (Γ →* G)] :
    partition (monodromyGroup e) G =
      LinearMap.trace ℚ _ (stateRepresentation ℚ G Γ e) := by
  have h : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  exact (div_eq_iff h).mpr (monodromy_trace_mul ℚ G e).symm

/-- For any space presented by `π₁(M,m) ≃* Γ ⋊ₑ ℤ`, its invariant is
the character of the monodromy action. -/
theorem invariant_of_monodromy {M : Type*} [TopologicalSpace M] (m : M)
    (e : MulAut Γ) [Finite (Γ →* G)]
    (presentation : FundamentalGroup M m ≃* monodromyGroup e) :
    invariant G m = LinearMap.trace ℚ _ (stateRepresentation ℚ G Γ e) :=
  (partition_congr _ G presentation).trans (monodromy_trace G e)

end CatLib.TQFT.FiniteGauge
