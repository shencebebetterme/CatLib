/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:43:36 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.FourthPullback
public import CatLib.GroupTheory.ScalarCohomologyULift

/-! # Change of coefficients for the monoidal nerve

Postcomposing a four-cocycle with a homomorphism of coefficient groups
respects the pentagon coboundary. In particular we can raise the coefficient
universe before pulling back to a group with larger labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalSimplex
open CategoryTheory

variable {M : Type*} [Category* M] [MonoidalCategory M]
    {A B : Type*} [CommGroup A] [CommGroup B] (f : A →* B)

theorem IsCocycle₄.map {z : MonoidalSimplex M 4 → A} (h : IsCocycle₄ z) :
    IsCocycle₄ (f ∘ z) := by
  intro x
  simpa only [map_mul, Function.comp_apply] using congrArg f (h x)

variable (M)
def mapCocycles₄ : cocycles₄ M A →* cocycles₄ M B where
  toFun z := ⟨_, IsCocycle₄.map f (z := z.val) z.property⟩
  map_one' := Subtype.ext (funext fun _ => map_one f)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul f _ _)

/-- Apply the coefficient homomorphism on the constant coefficient system. -/
def mapCoefficients₄ : FourthCohomology M A →* FourthCohomology M B :=
  QuotientGroup.map _ _ (mapCocycles₄ M f) (by
    rintro _ ⟨u,rfl⟩
    refine ⟨f ∘ u, Subtype.ext (funext fun x => ?_)⟩
    change coboundary₃ (f ∘ u) x = f (coboundary₃ u x)
    simp only [coboundary₃, Function.comp_apply, map_div, map_mul])

variable {M}

@[simp] theorem mapCoefficients₄_cls {z : MonoidalSimplex M 4 → A} (h : IsCocycle₄ z) :
    mapCoefficients₄ M f h.cls = (h.map f).cls := rfl

universe u v
variable {G A : Type u} [Group G] [CommGroup A] {H : Type (max u v)} [Group H]
    (D : Discrete H ⥤ M) [D.Monoidal]

/-- Pull the same class back to an action indexed in a larger universe.
The coefficients are lifted to match the universe of Lean's bar complex. -/
def fourthPullbackULift (x : FourthCohomology M A) :
    groupCohomology (trivialAssociatorCoefficients H (ULift.{max u v} A)) 4 :=
  fourthPullback D (mapCoefficients₄ M MulEquiv.ulift.symm.toMonoidHom x)

/-- The restriction to any small model is the ordinary pullback on that
model, by equality on the bar representatives. -/
theorem scalarULiftEquiv_fourthPullback (e : G ≃* H) (x : FourthCohomology M A) :
    scalarULiftEquiv A e 4 (fourthPullbackULift D x) =
      fourthPullback (Discrete.monoidalFunctor e.toMonoidHom ⋙ D) x := by
  refine Quotient.inductionOn x fun a => ?_
  have h : IsCocycle₄ a.val := a.property
  change scalarULiftEquiv A e 4 (fourthPullbackULift D h.cls) =
    fourthPullback _ h.cls
  rw [fourthPullbackULift, mapCoefficients₄_cls, fourthPullback_cls,
    fourthPullback_cls, IsFourCocycle.uliftEquiv_class]
  apply (IsFourCocycle.cohomologyClass_eq_iff _ _).mpr
  refine ⟨1, fun g b c d => ?_⟩
  simpa [pullCochain₄, fourCoboundary] using
    congrArg a.val (bar₄_precomp D e.toMonoidHom g b c d).symm

end CatLib.MonoidalSimplex
