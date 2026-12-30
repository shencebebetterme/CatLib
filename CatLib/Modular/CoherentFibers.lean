/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:56:29 +08:00
-/
module

public import CatLib.Modular.CoherentClasses
public import CatLib.Modular.ActionObstruction
public import CatLib.TensorCategory.Extension.CoprimeAction

/-! # The fibres of coherent lifting for a modular-data action

The zero locus of the third obstruction indexes the possible class
homomorphisms. Over each of these, the isomorphism classes of actual
actions have coordinates in one common second cohomology group. A choice
of an origin is needed independently in each fibre. The theorem on changes
of origin records the resulting translations.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDataEquiv
open CategoryTheory BraidedAutEquivClass
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
universe u v

variable {k : Type*} [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [BraidedFusionCategory k C]
    {r : RibbonStructure C} {G : Type (max u v)} [Group G]
    {ρ : G →* ModularDataEquiv k r r} (h : Pointwise ρ)

/-- The admissible homomorphisms are the actual zero locus, before
quotienting by simultaneous conjugation. -/
abbrev AdmissibleLifts := {τ : ClassLift ρ // actionObstruction₃ h τ = 0}

/-- The common translation group, defined using just the label action
and pointwise liftability. -/
abbrev ActionH₂ := groupCohomology (twistedCoefficients (labelCoefficients h)) 2

/-- Identify cohomology through an equality of actions on the same group. -/
def identifyCoefficients {a b : G →* MulAut (TensorIdentityAut C)} (p : a = b) :
    groupCohomology (twistedCoefficients a) 2 ≃+
      groupCohomology (twistedCoefficients b) 2 := by
  subst b
  exact AddEquiv.refl _

variable {τ : ClassLift ρ} (L : Lift (braidedClasses τ))

/-- Coordinates for one fibre, using an actual action as origin. -/
def actionCoordinates : LiftClasses (braidedClasses τ) ≃ ActionH₂ h :=
  L.classification.trans (identifyCoefficients (coefficients_eq h τ)).toEquiv

@[simp] theorem actionCoordinates_self :
    actionCoordinates h L (Quotient.mk _ L) = 0 := by
  change identifyCoefficients (coefficients_eq h τ)
    (L.classification (Quotient.mk _ L)) = _
  rw [L.classification_self, map_zero]

theorem actionCoordinates_add (M N : Lift (braidedClasses τ)) :
    actionCoordinates h L (Quotient.mk _ M) + actionCoordinates h M (Quotient.mk _ N) =
      actionCoordinates h L (Quotient.mk _ N) := by
  let f := identifyCoefficients (coefficients_eq h τ)
  exact (map_add f _ _).symm.trans (congrArg f (L.classification_add M N))

/-- Discard precisely the empty fibres. -/
def admissibleEquiv : CoherentClasses ρ ≃
    Σ t : AdmissibleLifts h, LiftClasses (braidedClasses t.val) where
  toFun x := ⟨⟨x.1, (actionObstruction₃_eq_zero_iff h x.1).mpr ⟨Quotient.out x.2⟩⟩, x.2⟩
  invFun x := ⟨x.1.val,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Each admissible lift admits a choice of coherent action. -/
def actionOrigin (t : AdmissibleLifts h) : Lift (braidedClasses t.val) :=
  Classical.choice ((actionObstruction₃_eq_zero_iff h t.val).mp t.property)

/-- With one origin in each fibre, the set of all coherent lifting
classes is a product. The first coordinate is the original homomorphism. -/
def coherentClassesEquiv (origin : ∀ t : AdmissibleLifts h, Lift (braidedClasses t.val)) :
    CoherentClasses ρ ≃ AdmissibleLifts h × ActionH₂ h :=
  (admissibleEquiv h).trans ((Equiv.sigmaCongrRight (β₂ := fun _ => ActionH₂ h)
    (fun t => actionCoordinates h (origin t))).trans (Equiv.sigmaEquivProd _ _))

@[simp] theorem coherentClassesEquiv_fst
    (origin : ∀ t : AdmissibleLifts h, Lift (braidedClasses t.val)) (x : CoherentClasses ρ) :
    ((coherentClassesEquiv h origin x).1).val = x.1 := rfl

/-- In the coprime case, forgetting coherence loses no information
about action isomorphism classes. No coprimality with the simple kernel
is needed for this assertion. -/
def coherentEquivOfCoprime [Finite G] (ρ : G →* ModularDataEquiv k r r)
    (cop : Nat.Coprime (Nat.card G) (Nat.card (TensorIdentityAut C))) :
    CoherentClasses ρ ≃ ClassLift ρ :=
  Equiv.ofBijective Sigma.fst (by
    constructor
    · rintro ⟨τ,L⟩ ⟨σ,M⟩ hs
      change τ = σ at hs
      subst σ
      have := Classical.choice (unique_lift_of_coprime (braidedClasses τ) cop)
      rw [Subsingleton.elim L M]
    · intro τ
      exact ⟨⟨τ, (Classical.choice (unique_lift_of_coprime (braidedClasses τ) cop)).default⟩,
        rfl⟩)

end CatLib.ModularDataEquiv
