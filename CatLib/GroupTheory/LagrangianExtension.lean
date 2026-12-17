/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:05:57 +08:00
-/
module

public import CatLib.GroupTheory.QuotientAssociatorUnique
public import CatLib.GroupTheory.SoftCohomology
public import CatLib.GroupTheory.RootableUnits
public import CatLib.GroupTheory.CharacterCount

/-! # Metric extensions with a marked Lagrangian kernel -/

@[expose] public section
noncomputable section
namespace CatLib
open AbelianThreeCocycle Multiplicative
open scoped Classical
attribute [local instance] rootableByUnitsOfIsAlgClosed
universe u
variable {B k : Type u} [CommGroup B] [Field k] [Finite B] {β γ : B → B → B → kˣ}

/-- An extension by the dual of B, marked by the projection onto B.
The polarization pairs its isotropic kernel perfectly with the quotient. -/
structure LagrangianExtension (k B : Type u) [Field k] [CommGroup B] [Finite B] where
  E : Type u
  [group : CommGroup E]
  [finite : Finite E]
  form : PreMetricForm k E
  metric : form.IsMetric
  p : E →* B
  surjective : Function.Surjective p
  isotropic : ∀ l ∈ p.ker, form.q l = 1
  size : Nat.card E = Nat.card B ^ 2

attribute [instance] LagrangianExtension.group LagrangianExtension.finite

namespace LagrangianExtension
variable (X Y : LagrangianExtension k B)

theorem card_ker : Nat.card X.p.ker = Nat.card B := by
  have e := Subgroup.card_ker_mul_card_of_surjective X.surjective
  rw [X.size,pow_two] at e
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos e

/-- Isometries are required to induce the identity on the specified quotient. -/
def Equivalent : Prop :=
  ∃ f : X.E ≃* Y.E, (∀ x, Y.p (f x) = X.p x) ∧ ∀ x, Y.form.q (f x) = X.form.q x

@[refl] theorem refl : X.Equivalent X := ⟨MulEquiv.refl _,fun _ => rfl,fun _ => rfl⟩

@[symm] theorem symm (e : X.Equivalent Y) : Y.Equivalent X := by
  obtain ⟨f,p,h⟩ := e
  exact ⟨f.symm,fun y => by simp [← p],fun y => by simp [← h]⟩

@[trans] theorem trans {Z : LagrangianExtension k B} (e : X.Equivalent Y)
    (d : Y.Equivalent Z) : X.Equivalent Z := by
  obtain ⟨f,p,h⟩ := e
  obtain ⟨g,r,s⟩ := d
  exact ⟨f.trans g,fun x => (r (f x)).trans (p x),fun x => (s (f x)).trans (h x)⟩

def isometrySetoid (k B : Type u) [Field k] [CommGroup B] [Finite B] : Setoid (LagrangianExtension k B) where
  r := Equivalent
  iseqv := ⟨refl,fun {X Y} => symm X Y,fun {X Y _} => trans X Y⟩

abbrev Classes (k B : Type u) [Field k] [CommGroup B] [Finite B] := Quotient (isometrySetoid k B)

def classOf : Classes k B := Quotient.mk _ X

theorem exists_twist : ∃ β, QuotientTwist X.p X.form.q β :=
  QuotientTwist.exists_of_isotropic X.surjective
    ⟨X.form.q,X.form.inv,X.form.polar_mul⟩ X.isotropic

def twist := X.exists_twist.choose

theorem realizes : QuotientTwist X.p X.form.q X.twist := X.exists_twist.choose_spec

theorem pull (e : X.Equivalent Y) (t : QuotientTwist Y.p Y.form.q β) :
    QuotientTwist X.p X.form.q β := by
  obtain ⟨f,p,h⟩ := e
  obtain ⟨d,v,a⟩ := t.crossing
  let w : cocycles Y.E kˣ := ⟨(_, _),v⟩
  have r := (AbelianThreeCocycle.pull f.toMonoidHom w).property
  refine ⟨t.cocycle,t.normalized,fun x => d (f x),?_,fun x => ?_⟩
  · change Laws (fun x y z => β (Y.p (f x)) (Y.p (f y)) (Y.p (f z)))
      (fun x y => d (f x) (Y.p (f y))) at r
    simpa only [p] using r
  · exact (congrArg (d (f x)) (p x).symm).trans ((a (f x)).trans (h x))

theorem change_twist (t : QuotientTwist X.p X.form.q β) (g : IsAssociatorCocycle γ)
    (n : IsNormalizedAssociator γ) (e : g.cohomologyClass = t.cocycle.cohomologyClass) :
    QuotientTwist X.p X.form.q γ := by
  obtain ⟨j,f⟩ := (g.cohomologyClass_eq_iff t.cocycle).mp e
  obtain ⟨d,v,a⟩ := t.crossing
  let w : cocycles X.E kˣ := ⟨(_, _),v⟩
  let l x y := j (X.p x) (X.p y)
  have r := (w * boundary X.E kˣ l).property
  refine ⟨g,n,fun x y => d x y * (j y (X.p x) / j (X.p x) y),?_,by simp [a]⟩
  change Laws (fun x y z => β (X.p x) (X.p y) (X.p z) * associatorCoboundary l x y z)
    (fun x y => d x (X.p y) * (l y x / l x y)) at r
  unfold IsAssociatorGauge at f
  simpa only [f,associatorCoboundary,l,map_mul] using r

variable [IsAlgClosed k]

def invariant : ScalarH3.soft B kˣ :=
  ⟨ofAdd X.realizes.cocycle.cohomologyClass,
    (ScalarH3.mem_soft X.realizes.cocycle).mpr (X.realizes.soft X.surjective)⟩

theorem invariant_eq (t : QuotientTwist X.p X.form.q β) :
    X.invariant.val = ofAdd t.cocycle.cohomologyClass :=
  congrArg ofAdd ((X.realizes.cocycle.cohomologyClass_eq_iff t.cocycle).mpr
    (X.realizes.unique X.surjective t))

theorem invariant_congr (e : X.Equivalent Y) : X.invariant = Y.invariant :=
  Subtype.ext (X.invariant_eq (X.pull Y e Y.realizes))

/-- The soft associator class on the marked quotient. -/
def toSoft (k B : Type u) [Field k] [CommGroup B] [Finite B] [IsAlgClosed k] : Classes k B → ScalarH3.soft B kˣ :=
  Quotient.lift (fun X : LagrangianExtension k B => X.invariant) (fun X Y => invariant_congr X Y)

end LagrangianExtension
end CatLib
