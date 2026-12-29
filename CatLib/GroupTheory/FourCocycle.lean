/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:38:05 +08:00
-/
module

public import CatLib.GroupTheory.AssociatorCohomology

/-! # Fourth group cohomology in multiplicative notation

A scalar defect of the pentagon has four inputs. The six faces of its bar
differential give the condition `δω = 1`. The coefficient action here is trivial.
See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*, §8.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory groupCohomology
universe u

/-- The multiplicative four-cocycle condition with trivial coefficient action. -/
def IsFourCocycle {G A : Type*} [Group G] [CommGroup A] (ω : G → G → G → G → A) : Prop :=
  ∀ a b c d e, ω b c d e * ω a (b*c) d e * ω a b c (d*e) =
    ω (a*b) c d e * ω a b (c*d) e * ω a b c d

/-- Restriction of a four-cocycle through a homomorphism. -/
theorem IsFourCocycle.comap {G H A : Type*} [Group G] [Group H] [CommGroup A]
    {ω : G → G → G → G → A} (h : IsFourCocycle ω) (f : H →* G) :
    IsFourCocycle (fun a b c d => ω (f a) (f b) (f c) (f d)) := by
  intro a b c d e
  simpa only [map_mul] using h (f a) (f b) (f c) (f d) (f e)

/-- The pentagon ratio of a scalar three-cochain `j`. -/
def fourCoboundary {G A : Type*} [Group G] [CommGroup A] (j : G → G → G → A) (a b c d : G) : A :=
  (j b c d * j a (b*c) d * j a b c) / (j (a*b) c d * j a b (c*d))

variable {G A : Type u} [Group G] [CommGroup A]

/-- Write a multiplicative four-cochain additively on the inhomogeneous bar complex. -/
def cochain₄ (ω : G → G → G → G → A) (p : Fin 4 → G) : Additive A :=
  .ofMul (ω (p 0) (p 1) (p 2) (p 3))

theorem d₃_apply (j : G → G → G → A) :
    inhomogeneousCochains.d (trivialAssociatorCoefficients G A) 3 (cochain₃ (A := A) j) =
      cochain₄ (A := A) (fourCoboundary j) := by
  let w := fun a b c => Additive.ofMul (j a b c)
  funext p
  change (inhomogeneousCochains.d (trivialAssociatorCoefficients G A) 3).hom _ p = _
  erw [inhomogeneousCochains.d_hom_apply (trivialAssociatorCoefficients G A) 3 (cochain₃ (A := A) j) p,
    Fin.sum_univ_four]
  change w (p 1) (p 2) (p 3) + ((-1 : ULift.{u} ℤ)^1 • w (p 0 * p 1) (p 2) (p 3) +
    (-1 : ULift.{u} ℤ)^2 • w (p 0) (p 1 * p 2) (p 3) +
    (-1 : ULift.{u} ℤ)^3 • w (p 0) (p 1) (p 2 * p 3) +
    (-1 : ULift.{u} ℤ)^4 • w (p 0) (p 1) (p 2)) =
    (w (p 1) (p 2) (p 3) + w (p 0) (p 1 * p 2) (p 3) + w (p 0) (p 1) (p 2)) -
    (w (p 0 * p 1) (p 2) (p 3) + w (p 0) (p 1) (p 2 * p 3))
  simp
  abel

/-- In degree four the alternating sum of the six faces vanishes exactly for four-cocycles. -/
theorem d₄_zero_iff (ω : G → G → G → G → A) :
    inhomogeneousCochains.d (trivialAssociatorCoefficients G A) 4 (cochain₄ (A := A) ω) = 0 ↔
      IsFourCocycle ω := by
  let w := fun a b c d => Additive.ofMul (ω a b c d)
  have atTuple (p : Fin 5 → G) :
      inhomogeneousCochains.d (trivialAssociatorCoefficients G A) 4 (cochain₄ (A := A) ω) p = 0 ↔
        ω (p 1) (p 2) (p 3) (p 4) * ω (p 0) (p 1 * p 2) (p 3) (p 4) *
          ω (p 0) (p 1) (p 2) (p 3 * p 4) =
        ω (p 0 * p 1) (p 2) (p 3) (p 4) * ω (p 0) (p 1) (p 2 * p 3) (p 4) *
          ω (p 0) (p 1) (p 2) (p 3) := by
    change (inhomogeneousCochains.d (trivialAssociatorCoefficients G A) 4).hom _ p = _ ↔ _
    erw [inhomogeneousCochains.d_hom_apply (trivialAssociatorCoefficients G A) 4
      (cochain₄ (A := A) ω) p, Fin.sum_univ_five]
    change w (p 1) (p 2) (p 3) (p 4) +
      ((-1 : ULift.{u} ℤ)^1 • w (p 0 * p 1) (p 2) (p 3) (p 4) +
      (-1 : ULift.{u} ℤ)^2 • w (p 0) (p 1 * p 2) (p 3) (p 4) +
      (-1 : ULift.{u} ℤ)^3 • w (p 0) (p 1) (p 2 * p 3) (p 4) +
      (-1 : ULift.{u} ℤ)^4 • w (p 0) (p 1) (p 2) (p 3 * p 4) +
      (-1 : ULift.{u} ℤ)^5 • w (p 0) (p 1) (p 2) (p 3)) = 0 ↔
      w (p 1) (p 2) (p 3) (p 4) + w (p 0) (p 1 * p 2) (p 3) (p 4) +
        w (p 0) (p 1) (p 2) (p 3 * p 4) =
      w (p 0 * p 1) (p 2) (p 3) (p 4) + w (p 0) (p 1) (p 2 * p 3) (p 4) +
        w (p 0) (p 1) (p 2) (p 3)
    simp
    constructor <;> intro h <;> abel_nf at h ⊢ <;> grind
  exact ⟨fun h a b c d e => (atTuple ![a,b,c,d,e]).mp (congrFun h _),
    fun h => funext fun p => (atTuple p).mpr (h _ _ _ _ _)⟩

namespace IsFourCocycle
variable {ω η : G → G → G → G → A}

/-- The class `[ω] ∈ H⁴(G,A)`. -/
def cohomologyClass (h : IsFourCocycle ω) : groupCohomology (trivialAssociatorCoefficients G A) 4 :=
  π _ 4 (cocyclesMk (A := trivialAssociatorCoefficients G A) _ ((d₄_zero_iff ω).mpr h))

/-- Equality of four-dimensional obstruction classes is a change of associator by a three-cochain. -/
theorem cohomologyClass_eq_iff (h : IsFourCocycle ω) (h' : IsFourCocycle η) :
    h.cohomologyClass = h'.cohomologyClass ↔
      ∃ j : G → G → G → A, ∀ a b c d, ω a b c d = η a b c d * fourCoboundary j a b c d := by
  unfold cohomologyClass
  erw [cohomologyClass_eq_iff_boundary 3, iCocycles_mk, iCocycles_mk]
  constructor
  · rintro ⟨f,hf⟩
    let j (a b c : G) : A := (f ![a,b,c]).toMul
    have hj : cochain₃ (A := A) j = f := by
      funext p
      exact congrArg f (List.ofFn_inj.mp (by simp [List.ofFn_succ]))
    rw [← hj, d₃_apply] at hf
    refine ⟨j, fun a b c d => ?_⟩
    have eq := congrFun hf ![a,b,c,d]
    change fourCoboundary j a b c d = ω a b c d / η a b c d at eq
    rw [eq, mul_div_cancel]
  · rintro ⟨j,hj⟩
    refine ⟨cochain₃ (A := A) j, ?_⟩
    rw [d₃_apply]
    funext p
    change fourCoboundary j (p 0) (p 1) (p 2) (p 3) =
      ω (p 0) (p 1) (p 2) (p 3) / η (p 0) (p 1) (p 2) (p 3)
    rw [hj, mul_div_cancel_left]

/-- The scalar pentagon obstruction vanishes exactly for coboundaries. -/
theorem cohomologyClass_eq_zero_iff (h : IsFourCocycle ω) :
    h.cohomologyClass = 0 ↔ ∃ j : G → G → G → A, ∀ a b c d, ω a b c d = fourCoboundary j a b c d := by
  have one : IsFourCocycle (fun _ _ _ _ : G => (1 : A)) := by intro a b c d e; simp
  have z : one.cohomologyClass = 0 := by
    unfold cohomologyClass
    rw [← map_zero (π (trivialAssociatorCoefficients G A) 4).hom]
    apply congrArg
    apply (ModuleCat.mono_iff_injective (iCocycles (trivialAssociatorCoefficients G A) 4)).mp inferInstance
    erw [iCocycles_mk, map_zero]
    rfl
  rw [← z, h.cohomologyClass_eq_iff one]
  simp only [one_mul]

end IsFourCocycle
/-- Every class in `H⁴(G,A)` admits a multiplicative representative. -/
theorem exists_fourCocycle_of_class (ξ : groupCohomology (trivialAssociatorCoefficients G A) 4) :
    ∃ (ω : G → G → G → G → A) (h : IsFourCocycle ω), h.cohomologyClass = ξ := by
  let V := trivialAssociatorCoefficients G A
  refine groupCohomology_induction_on (A := V) ξ fun z => ?_
  let f := iCocycles V 4 z
  let ω (a b c d : G) : A := (f ![a,b,c,d]).toMul
  have hf : cochain₄ (A := A) ω = f := by
    funext p
    exact congrArg f (List.ofFn_inj.mp (by simp [List.ofFn_succ]))
  have hw : IsFourCocycle ω := by
    apply (d₄_zero_iff ω).mp
    rw [hf, ← inhomogeneousCochains.d_def]
    exact ConcreteCategory.congr_hom ((inhomogeneousCochains V).iCycles_d 4 5) z
  refine ⟨ω, hw, congrArg (π V 4) ?_⟩
  apply (ModuleCat.mono_iff_injective (iCocycles V 4)).mp inferInstance
  exact (iCocycles_mk _ _).trans hf

end CatLib
