module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Twisted Burnside counting and fixed-point traces

For an equivariant permutation `e` of a `G`-set `X`, a pair `(x,g)` with
`g • x = e(x)` describes a field glued using `e`. Its orbit in `X/G` must be
fixed. Each such orbit contributes one copy of `G`, noncanonically.
For finite `X` the fixed orbit count is the trace of pullback on functions.

This is an equivariant version of `MulAction.sigmaFixedByEquivOrbitsProdGroup`.
For the finite gauge theory context see Freed and Quinn, *Chern–Simons
Theory with Finite Gauge Group*, §2.
-/

@[expose] public section
noncomputable section

namespace CatLib.TQFT.FiniteGauge
open MulAction

variable (G : Type*) [Group G] {X : Type*} [MulAction G X]

/-- Choosing `t • x = y` identifies the transporters `g • x = y` with
`Stab(x)` by `g ↦ t⁻¹ g`. -/
def transporterEquivStabilizer (x y : X) (h : y ∈ orbit G x) :
    {g : G // g • x = y} ≃ stabilizer G x :=
  let ht : ∃ t : G, t • x = y := h
  (Equiv.mulLeft ht.choose⁻¹).subtypeEquiv fun g => by
    change g • x = y ↔ (ht.choose⁻¹ * g) • x = x
    rw [mul_smul, inv_smul_eq_iff, ht.choose_spec]

variable (e : Equiv.Perm X) (h : ∀ g : G, ∀ x, e (g • x) = g • e x)
local notation "Ω" => orbitRel.Quotient G X

/-- The induced permutation `[x] ↦ [e(x)]` on `X/G`. -/
def induced : Equiv.Perm Ω :=
  Quotient.congr e fun x y => by
    change (∃ g : G, g • y = x) ↔ ∃ g : G, g • e y = e x
    exact exists_congr fun g => by rw [← h, e.apply_eq_iff_eq]

/-- On a representative the induced action sends `[x]` to `[e(x)]`. -/
@[simp] theorem induced_mk (x : X) :
    induced G e h (Quotient.mk (orbitRel G X) x) = Quotient.mk (orbitRel G X) (e x) := rfl

/-- An orbit `q` is fixed precisely when a representative `x` can be
transported to `e(x)`. This criterion works for every representative. -/
theorem induced_fixed_iff (q : Ω) (x : orbit G q.out) :
    induced G e h q = q ↔ ∃ g : G, g • (x : X) = e x := by
  have hx : Quotient.mk (orbitRel G X) x.val = q := (Quotient.sound x.property).trans q.out_eq
  change _ ↔ orbitRel G X (e x.val) x.val
  rw [← Quotient.eq, ← induced_mk G e h, hx]

/-- Twisted Burnside bijection `{(x,g) | g • x = e(x)} ≃ Fix(ē) × G`.
The choices of orbit representatives and transporters require no finiteness. -/
def twistedBurnsideEquiv :
    {p : X × G // p.2 • p.1 = e p.1} ≃ {q : Ω // induced G e h q = q} × G := by
  let T (x : X) := {g : G // g • x = e x}
  let F (q : Ω) := Σ x : orbit G q.out, T x.val
  let fixed (q : Ω) := induced G e h q = q
  have support (q) : F q → fixed q := fun ⟨x, g⟩ =>
    (induced_fixed_iff G e h q x).mpr ⟨g.val, g.property⟩
  have fiber (q : Subtype fixed) : F q.val ≃ G :=
    calc
      _ ≃ Σ _ : orbit G q.val.out, stabilizer G q.val.out :=
        Equiv.sigmaCongrRight fun x =>
          (transporterEquivStabilizer G x.val (e x.val)
            ((induced_fixed_iff G e h q.val x).mp q.property)).trans
              (stabilizerEquivStabilizerOfOrbitRel x.property).toEquiv
      _ ≃ orbit G q.val.out × stabilizer G q.val.out := Equiv.sigmaEquivProd _ _
      _ ≃ G := orbitProdStabilizerEquivGroup G q.val.out
  exact calc
    _ ≃ Σ x : X, T x := Equiv.subtypeProdEquivSigmaSubtype fun x g => g • x = e x
    _ ≃ Σ qx : Σ q : Ω, orbit G q.out, T qx.2 := (selfEquivSigmaOrbits G X).sigmaCongrLeft'
    _ ≃ Σ q : Ω, F q := Equiv.sigmaAssoc fun (q : Ω) (x : orbit G q.out) => T x
    _ ≃ Σ q : Subtype fixed, F q.val := (Equiv.sigmaSubtypeEquivOfSubset F fixed support).symm
    _ ≃ Σ _ : Subtype fixed, G := Equiv.sigmaCongrRight fiber
    _ ≃ _ := Equiv.sigmaEquivProd _ _

/-- The twisted Burnside count `#{(x,g) | g • x = e(x)} = #Fix(ē) · #G`. -/
theorem twistedBurnside :
    Nat.card {p : X × G // p.2 • p.1 = e p.1} =
      Nat.card {q : Ω // induced G e h q = q} * Nat.card G := by
  rw [Nat.card_congr (twistedBurnsideEquiv G e h), Nat.card_prod]

/-- For any self-map of a finite set, the trace of `u ↦ u ∘ f` is the
fixed-point count in the coefficient semiring. -/
theorem trace_pullback (k : Type*) [CommSemiring k] {Y : Type*} [Finite Y] (f : Y → Y) :
    LinearMap.trace k _ (LinearMap.funLeft k k f) = (Nat.card {y // f y = y} : k) := by
  classical
  let := Fintype.ofFinite Y
  rw [LinearMap.trace_eq_matrix_trace k (Pi.basisFun k Y), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  simp [Matrix.trace, Pi.single_apply]

/-- The trace on orbit functions, multiplied by `#G`, counts twisted pairs
over any commutative semiring, without dividing by the group order. -/
theorem twistedBurnside_trace (k : Type*) [CommSemiring k] [Finite Ω] :
    LinearMap.trace k _ (LinearMap.funLeft k k (induced G e h)) * (Nat.card G : k) =
      (Nat.card {p : X × G // p.2 • p.1 = e p.1} : k) := by
  rw [trace_pullback, twistedBurnside G e h, Nat.cast_mul]

end CatLib.TQFT.FiniteGauge
