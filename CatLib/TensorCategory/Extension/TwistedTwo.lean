/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:10:02 +08:00
-/
module

public import CatLib.GroupTheory.TwistedCohomology

/-! # Multiplicative representatives of twisted second cohomology

For an action `ρ : G →* MulAut A`, the cocycle and gauge equations for
comparing lifts are the equations of Mathlib's inhomogeneous bar complex.
-/

@[expose] public section
noncomputable section
open CategoryTheory groupCohomology
namespace CatLib
universe u

/-- The two-cocycle equation `j(ab,c) j(a,b) = (a ⋅ j(b,c)) j(a,bc)`. -/
def IsTwistedTwoCocycle {G A : Type*} [Group G] [CommGroup A] (ρ : G →* MulAut A)
    (j : G → G → A) : Prop :=
  ∀ a b c, j (a*b) c * j a b = ρ a (j b c) * j a (b*c)

variable {G A : Type u} [Group G] [CommGroup A] (ρ : G →* MulAut A)

/-- A multiplicative one-cochain as a cochain in the bar complex. -/
def cochain₁ (s : G → A) (p : Fin 1 → G) : Additive A := .ofMul (s (p 0))

/-- The first differential in multiplicative form. -/
theorem twisted_d₁_apply (s : G → A) :
    inhomogeneousCochains.d (twistedCoefficients ρ) 1 (cochain₁ (A := A) s) =
      cochain₂ (A := A) (fun a b => ρ a (s b) * s a / s (a*b)) := by
  funext p
  change (inhomogeneousCochains.d (twistedCoefficients ρ) 1).hom _ p = _
  erw [inhomogeneousCochains.d_hom_apply (twistedCoefficients ρ) 1 (cochain₁ (A := A) s) p,
    Fin.sum_univ_two]
  change Additive.ofMul (ρ (p 0) (s (p 1))) +
    ((-1 : ULift.{u} ℤ)^1 • Additive.ofMul (s (p 0 * p 1)) +
    (-1 : ULift.{u} ℤ)^2 • Additive.ofMul (s (p 0))) =
    (Additive.ofMul (ρ (p 0) (s (p 1))) + Additive.ofMul (s (p 0))) -
      Additive.ofMul (s (p 0 * p 1))
  simp
  abel

/-- The second differential is zero precisely at multiplicative two-cocycles. -/
theorem twisted_d₂_zero_iff (j : G → G → A) :
    inhomogeneousCochains.d (twistedCoefficients ρ) 2 (cochain₂ (A := A) j) = 0 ↔
      IsTwistedTwoCocycle ρ j := by
  rw [twisted_d₂_apply]
  constructor
  · intro h a b c
    have e : twistedCoboundary ρ j a b c = 1 := congrFun h ![a,b,c]
    exact (div_eq_one.mp e).symm
  · intro h
    funext p
    exact show twistedCoboundary ρ j (p 0) (p 1) (p 2) = 1 from
      div_eq_one.mpr (h _ _ _).symm

namespace IsTwistedTwoCocycle
variable {ρ} {j l : G → G → A}

/-- The class `[j] ∈ H²(G,A)` for the given action. -/
def cohomologyClass (h : IsTwistedTwoCocycle ρ j) : groupCohomology (twistedCoefficients ρ) 2 :=
  π _ 2 (cocyclesMk (A := twistedCoefficients ρ) _ ((twisted_d₂_zero_iff ρ j).mpr h))

/-- The pointwise product of twisted cocycles represents the sum of their classes. -/
theorem cohomologyClass_mul (h : IsTwistedTwoCocycle ρ j) (h' : IsTwistedTwoCocycle ρ l)
    {p : G → G → A} (hp : IsTwistedTwoCocycle ρ p) (e : p = j * l) :
    hp.cohomologyClass = h.cohomologyClass + h'.cohomologyClass := by
  subst p
  unfold cohomologyClass
  rw [← map_add]
  apply congrArg
  apply (ModuleCat.mono_iff_injective (iCocycles (twistedCoefficients ρ) 2)).mp inferInstance
  rw [map_add, iCocycles_mk, iCocycles_mk, iCocycles_mk]
  rfl

/-- The ratio of two cocycles is a coboundary iff the classes agree. -/
theorem cohomologyClass_eq_iff (h : IsTwistedTwoCocycle ρ j) (h' : IsTwistedTwoCocycle ρ l) :
    h.cohomologyClass = h'.cohomologyClass ↔
      ∃ s : G → A, ∀ a b, j a b * s (a*b) = l a b * (ρ a (s b) * s a) := by
  unfold cohomologyClass
  erw [cohomologyClass_eq_iff_boundary 1, iCocycles_mk, iCocycles_mk]
  constructor
  · rintro ⟨f,hf⟩
    let s (a : G) : A := (f ![a]).toMul
    have hs : cochain₁ (A := A) s = f := by
      funext p
      exact congrArg f (List.ofFn_inj.mp (by simp [List.ofFn_succ]))
    rw [← hs, twisted_d₁_apply] at hf
    refine ⟨s, fun a b => ?_⟩
    have eq := congrFun hf ![a,b]
    change ρ a (s b) * s a / s (a*b) = j a b / l a b at eq
    rw [mul_comm (l a b)]
    exact div_eq_div_iff_mul_eq_mul.mp eq.symm
  · rintro ⟨s,hs⟩
    refine ⟨cochain₁ (A := A) s, ?_⟩
    rw [twisted_d₁_apply]
    funext p
    change ρ (p 0) (s (p 1)) * s (p 0) / s (p 0 * p 1) = j (p 0) (p 1) / l (p 0) (p 1)
    symm
    rw [div_eq_div_iff_mul_eq_mul, hs, mul_comm (l _ _)]

end IsTwistedTwoCocycle

/-- Every class in twisted `H²` has a multiplicative two-cocycle representative. -/
theorem exists_twistedTwoCocycle_of_class (ξ : groupCohomology (twistedCoefficients ρ) 2) :
    ∃ (j : G → G → A) (h : IsTwistedTwoCocycle ρ j), h.cohomologyClass = ξ := by
  let V := twistedCoefficients ρ
  refine groupCohomology_induction_on (A := V) ξ fun z => ?_
  let f := iCocycles V 2 z
  let j (a b : G) : A := (f ![a,b]).toMul
  have hf : cochain₂ (A := A) j = f := by
    funext p
    exact congrArg f (List.ofFn_inj.mp (by simp [List.ofFn_succ]))
  have hj : IsTwistedTwoCocycle ρ j := by
    apply (twisted_d₂_zero_iff ρ j).mp
    rw [hf, ← inhomogeneousCochains.d_def]
    exact ConcreteCategory.congr_hom ((inhomogeneousCochains V).iCycles_d 2 3) z
  refine ⟨j, hj, congrArg (π V 2) ?_⟩
  apply (ModuleCat.mono_iff_injective (iCocycles V 2)).mp inferInstance
  exact (iCocycles_mk _ _).trans hf

end CatLib
