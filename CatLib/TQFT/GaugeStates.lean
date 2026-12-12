module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Data.Rat.Cast.Order

/-!
# Untwisted finite gauge theory on connected spaces

For a based connected space with fundamental group `Γ`, based holonomies
are homomorphisms `Γ →* G`. Changing the framing at the basepoint acts by
simultaneous conjugation. The state space consists of functions on the
orbit set. In the closed-manifold count each orbit carries the reciprocal
of the order of its stabilizer.

See D. Freed and F. Quinn, *Chern–Simons Theory with Finite Gauge Group*,
§2 (arXiv:hep-th/9111004), for the finite path integral.
-/

@[expose] public section
noncomputable section
namespace CatLib.TQFT.FiniteGauge

variable (Γ G : Type*) [Group Γ] [Group G]

/-- Change of framing, `(g • ρ)(a) = g ρ(a) g⁻¹`. The action is local to
this construction so other actions on homomorphisms remain available. -/
@[instance_reducible] def conjugation : MulAction G (Γ →* G) where
  smul g ρ := (MulAut.conj g).toMonoidHom.comp ρ
  one_smul ρ := by
    ext a
    change 1 * ρ a * (1 : G)⁻¹ = _
    simp
  mul_smul g h ρ := by
    ext a
    change g * h * ρ a * (g * h)⁻¹ = g * (h * ρ a * h⁻¹) * g⁻¹
    simp [mul_assoc]

attribute [local instance] conjugation

/-- Isomorphism classes `(Γ →* G) / G` of flat fields. -/
abbrev Fields := MulAction.orbitRel.Quotient G (Γ →* G)

/-- States are functions on isomorphism classes, `V(Γ) = k^((Γ →* G)/G)`. -/
abbrev States (k : Type*) (Γ G : Type*) [Group Γ] [Group G] := Fields Γ G → k

theorem states_finrank (k : Type*) [Field k] [Finite (Γ →* G)] :
    Module.finrank k (States k Γ G) = Nat.card (Fields Γ G) := by
  let := Fintype.ofFinite (Fields Γ G)
  rw [Nat.card_eq_fintype_card]
  exact Module.finrank_pi k

/-- The gauge automorphisms of `ρ` centralize its image. -/
theorem fixes_iff (g : G) (ρ : Γ →* G) :
    g • ρ = ρ ↔ ∀ a, Commute g (ρ a) := by
  constructor
  · intro h a
    exact mul_inv_eq_iff_eq_mul.mp (show g * ρ a * g⁻¹ = ρ a from DFunLike.congr_fun h a)
  · intro h
    ext a
    exact mul_inv_eq_iff_eq_mul.mpr (show g * ρ a = ρ a * g from h a)

/-- Burnside's bijection counts fields with a chosen automorphism.
The resulting equivalence is noncanonical and uses orbit representatives. -/
def fieldsWithAutomorphism :
    (Σ ρ : Γ →* G, {g : G // ∀ a, Commute g (ρ a)}) ≃ Fields Γ G × G :=
  calc
    _ ≃ {p : (Γ →* G) × G // ∀ a, Commute p.2 (p.1 a)} :=
      (Equiv.subtypeProdEquivSigmaSubtype _).symm
    _ ≃ {p : G × (Γ →* G) // p.1 • p.2 = p.2} :=
      (Equiv.prodComm _ _).subtypeEquiv fun p => (fixes_iff Γ G p.2 p.1).symm
    _ ≃ Σ g : G, MulAction.fixedBy (Γ →* G) g :=
      Equiv.subtypeProdEquivSigmaSubtype fun (g : G) (ρ : Γ →* G) => g • ρ = ρ
    _ ≃ _ := MulAction.sigmaFixedByEquivOrbitsProdGroup G (Γ →* G)

/-- For finite gauge group and finitely many based fields the connected
partition function is `Z(Γ) = |Hom(Γ,G)| / |G|` in `ℚ`.
For infinite holonomy sets this expression uses the `Nat.card` convention
of zero. The path integral and trace theorems require finite holonomy sets. -/
def partition [Finite G] : ℚ :=
  (Nat.card (Γ →* G) : ℚ) / Nat.card G

/-- Replacing `Γ` by an isomorphic group preserves `Z`. -/
theorem partition_congr {Λ : Type*} [Group Λ] [Finite G]
    (e : Γ ≃* Λ) :
    partition Γ G = partition Λ G := by
  unfold partition
  rw [Nat.card_congr (show (Γ →* G) ≃ (Λ →* G) from e.monoidHomCongrLeftEquiv)]

/-- Groupoid cardinality formula. Each field contributes `1 / |Aut(ρ)|`
to the finite path integral. -/
theorem partition_eq_sum [Finite G] [Finite (Γ →* G)] [Fintype (Fields Γ G)] :
    partition Γ G = ∑ q : Fields Γ G,
      (Nat.card (MulAction.stabilizer G q.out) : ℚ)⁻¹ := by
  unfold partition
  rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits G (Γ →* G)), Nat.card_sigma,
    Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G q.out)
  rw [Nat.card_prod] at h
  have hG : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hS : (Nat.card (MulAction.stabilizer G q.out) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← div_eq_mul_inv, div_eq_iff hG, ← h, Nat.cast_mul, mul_left_comm, inv_mul_cancel₀ hS, mul_one]

end CatLib.TQFT.FiniteGauge
