/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:43:38 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.FourthCohomology
public import CatLib.CategoryTheory.Monoidal.BarSimplex
public import CatLib.GroupTheory.FourCocyclePullback

/-! # Pullback from the monoidal nerve to fourth group cohomology

The monoidal functor defining an action yields a map from the group
bar construction. Its face identities send tetrahedral coboundaries
to group coboundaries and six-face equations to group four-cocycles.
-/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalSimplex

open CategoryTheory
set_option backward.isDefEq.respectTransparency false
universe u
variable {M : Type*} [Category* M] [MonoidalCategory M]
    {G A : Type u} [Group G] [CommGroup A]
    (D : Discrete G ⥤ M) [D.Monoidal]

/-- Restrict a four-cochain along a monoidal action. -/
def pullCochain₄ (ω : MonoidalSimplex M 4 → A) (a b c d : G) : A :=
  ω (bar₄ D a b c d)

theorem pullCochain₄_coboundary (u : MonoidalSimplex M 3 → A) :
    pullCochain₄ D (coboundary₃ u) =
      fourCoboundary (fun a b c => u (bar₃ D a b c)) := by
  funext a b c d
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := faces₄ D a b c d
  simp only [pullCochain₄,coboundary₃,h₀,h₁,h₂,h₃,h₄,fourCoboundary]

theorem IsCocycle₄.pull {ω : MonoidalSimplex M 4 → A} (h : IsCocycle₄ ω) :
    IsFourCocycle (pullCochain₄ D ω) := by
  intro a b c d e
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := faces₅ D a b c d e
  simpa only [h₀,h₁,h₂,h₃,h₄,h₅,pullCochain₄] using h (bar₅ D a b c d e)

/-- The actual pullback on fourth cohomology with trivial coefficients. -/
def fourthPullback : FourthCohomology M A →
    groupCohomology (trivialAssociatorCoefficients G A) 4 :=
  Quotient.lift (fun ω : cocycles₄ M A =>
    (IsCocycle₄.pull D (ω := ω.val) ω.property).cohomologyClass) (by
      intro ω η e
      have q : (IsCocycle₄.cls (c := ω.val) ω.property) =
          IsCocycle₄.cls (c := η.val) η.property := Quotient.sound e
      obtain ⟨u,hu⟩ := (IsCocycle₄.cls_eq_iff _ _).mp q
      apply (IsFourCocycle.cohomologyClass_eq_iff _ _).mpr
      refine ⟨fun a b c => u (bar₃ D a b c),?_⟩
      intro a b c d
      rw [← pullCochain₄_coboundary]
      exact hu _)

theorem fourthPullback_cls {ω : MonoidalSimplex M 4 → A} (h : IsCocycle₄ ω) :
    fourthPullback D h.cls = (h.pull D).cohomologyClass := rfl

open groupCohomology

/-- Multiplication in the nerve cohomology becomes addition in the
group cohomology of the trivial module. -/
theorem fourthPullback_mul (x y : FourthCohomology M A) :
    fourthPullback D (x*y) = fourthPullback D x + fourthPullback D y := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  change fourthPullback D (IsCocycle₄.cls (c := (a*b).val) (a*b).property) =
    fourthPullback D (IsCocycle₄.cls (c := a.val) a.property) +
    fourthPullback D (IsCocycle₄.cls (c := b.val) b.property)
  rw [fourthPullback_cls, fourthPullback_cls, fourthPullback_cls]
  unfold IsFourCocycle.cohomologyClass
  rw [← map_add (π (trivialAssociatorCoefficients G A) 4).hom]
  apply congrArg
  apply (ModuleCat.mono_iff_injective (iCocycles (trivialAssociatorCoefficients G A) 4)).mp
    inferInstance
  erw [iCocycles_mk, map_add, iCocycles_mk, iCocycles_mk]
  rfl

@[simp] theorem fourthPullback_one :
    fourthPullback D (1 : FourthCohomology M A) = 0 := by
  have h := fourthPullback_mul D (1 : FourthCohomology M A) 1
  simpa only [one_mul, left_eq_add] using h

@[simp] theorem fourthPullback_inv (x : FourthCohomology M A) :
    fourthPullback D x⁻¹ = -fourthPullback D x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← fourthPullback_mul]
  exact (congrArg (fourthPullback D) (inv_mul_cancel x)).trans (fourthPullback_one D)

/-- Restriction along homomorphisms agrees with the existing group
cohomology map. -/
theorem fourthPullback_precomp {H : Type u} [Group H] (f : H →* G)
    (x : FourthCohomology M A) :
    fourthPullback (Discrete.monoidalFunctor f ⋙ D) x =
      scalarPullback A f 4 (fourthPullback D x) := by
  refine Quotient.inductionOn x fun a => ?_
  have h : IsCocycle₄ a.val := a.property
  change fourthPullback _ h.cls = scalarPullback A f 4 (fourthPullback _ h.cls)
  rw [fourthPullback_cls, fourthPullback_cls, IsFourCocycle.pullback_class]
  apply (IsFourCocycle.cohomologyClass_eq_iff _ _).mpr
  exact ⟨1,by intros; simp [pullCochain₄,bar₄_precomp,fourCoboundary]⟩

/-- A change of universe followed by its inverse cancels on pullbacks,
since the corresponding bar simplices are equal. -/
theorem fourthPullback_cancel {H : Type*} [Group H] (e : G ≃* H)
    (x : FourthCohomology M A) :
    fourthPullback (Discrete.monoidalFunctor e.toMonoidHom ⋙
      Discrete.monoidalFunctor e.symm.toMonoidHom ⋙ D) x = fourthPullback D x := by
  refine Quotient.inductionOn x fun a => ?_
  have h : IsCocycle₄ a.val := a.property
  change fourthPullback _ h.cls = fourthPullback D h.cls
  rw [fourthPullback_cls, fourthPullback_cls]
  apply (IsFourCocycle.cohomologyClass_eq_iff _ _).mpr
  refine ⟨1,fun b c d t => ?_⟩
  simp [pullCochain₄,bar₄_precomp,fourCoboundary]

end CatLib.MonoidalSimplex
