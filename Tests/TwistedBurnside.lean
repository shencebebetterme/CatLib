import CatLib.TQFT.TwistedBurnside

/-! # Burnside counting, right translation, and the trace of constant pullback -/

noncomputable section
open CatLib.TQFT.FiniteGauge MulAction

variable (G : Type*) [Group G] (X : Type*) [MulAction G X]
local notation "Ω" => orbitRel.Quotient G X

/-- Identity gluing reduces to Burnside's usual count of pairs `(x,g)` with `g • x = x`. -/
example : Nat.card {p : X × G // p.2 • p.1 = p.1} = Nat.card Ω * Nat.card G := by
  let e := Equiv.refl X
  have h : ∀ g : G, ∀ x, e (g • x) = g • e x := fun _ _ => rfl
  have fix : ∀ q : Ω, induced G e h q = q := fun q =>
    Quotient.inductionOn q fun _ => rfl
  exact (twistedBurnside G e h).trans
    (congrArg (· * Nat.card G) (Nat.card_congr (Equiv.subtypeUnivEquiv fix)))

/-- A right translation is left-equivariant. Its action on the unique
left orbit fixes that orbit even for `a ≠ 1`. -/
example (a : G) :
    Nat.card {p : G × G // p.2 * p.1 = p.1 * a} = Nat.card G := by
  let e := Equiv.mulRight a
  have h : ∀ g : G, ∀ x, e (g • x) = g • e x := fun g x => mul_assoc g x a
  let : Subsingleton (orbitRel.Quotient G G) :=
    (pretransitive_iff_subsingleton_quotient G G).mp inferInstance
  have fix : ∀ q : orbitRel.Quotient G G, induced G e h q = q :=
    fun _ => Subsingleton.elim _ _
  have one : Nat.card {q : orbitRel.Quotient G G // induced G e h q = q} = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨⟨Quotient.mk _ 1, fix _⟩⟩⟩
  exact (twistedBurnside G e h).trans (by rw [one, one_mul])

example (k : Type*) [CommSemiring k] [Finite X] (x : X) :
    LinearMap.trace k _ (LinearMap.funLeft k k (fun _ : X => x)) = 1 := by
  have one : Nat.card {y : X // x = y} = 1 :=
    Nat.card_eq_one_iff_exists.mpr ⟨⟨x, rfl⟩, fun y => Subtype.ext y.property.symm⟩
  rw [trace_pullback, one, Nat.cast_one]

#print axioms transporterEquivStabilizer
#print axioms induced
#print axioms induced_mk
#print axioms induced_fixed_iff
#print axioms twistedBurnsideEquiv
#print axioms twistedBurnside
#print axioms trace_pullback
#print axioms twistedBurnside_trace
