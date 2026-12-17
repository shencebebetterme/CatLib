/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:36:19 +08:00
-/
module

public import CatLib.GroupTheory.AssociatorCohomology

/-! # Multiplicative third cohomology for an arbitrary action

For `ρ : G →* MulAut A` the first term of the bar differential is acted on by `ρ`.
We identify the multiplicative equation and its changes of gauge with Mathlib's
inhomogeneous complex. See Etingof, Nikshych and Ostrik, *Fusion categories and
homotopy theory*, §8 for this obstruction in the extension problem.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory groupCohomology
universe u

/-- The multiplicative equation `δω = 1` with nontrivial coefficient action. -/
def IsTwistedThreeCocycle {G A : Type*} [Group G] [CommGroup A] (ρ : G →* MulAut A)
    (ω : G → G → G → A) : Prop :=
  ∀ a b c d, ω (a*b) c d * ω a b (c*d) = ω a b c * ω a (b*c) d * ρ a (ω b c d)

/-- Multiplicative coboundary `δj(a,b,c) = ρ(a)(j(b,c)) j(a,bc) / (j(ab,c) j(a,b))`. -/
def twistedCoboundary {G A : Type*} [Group G] [CommGroup A] (ρ : G →* MulAut A)
    (j : G → G → A) (a b c : G) : A :=
  (ρ a (j b c) * j a (b*c)) / (j (a*b) c * j a b)

variable {G A : Type u} [Group G] [CommGroup A] (ρ : G →* MulAut A)

/-- The additive integral representation associated to an action by automorphisms. -/
def coefficientAction : Representation (ULift.{u} ℤ) G (Additive A) where
  toFun g := by
    let f : Additive A →+ Additive A :=
      { toFun := fun x => .ofMul (ρ g x.toMul)
        map_zero' := map_one (ρ g)
        map_add' := fun x y => map_mul (ρ g) x.toMul y.toMul }
    exact { f with map_smul' := fun r x => f.map_zsmul r.down x }
  map_one' := by
    ext x
    change ρ 1 x.toMul = x.toMul
    rw [map_one]
    rfl
  map_mul' g h := by
    ext x
    change ρ (g*h) x.toMul = ρ g (ρ h x.toMul)
    rw [map_mul]
    rfl

abbrev twistedCoefficients := Rep.of (coefficientAction ρ)

/-- The first face of `d²j` incorporates the action of `a` on `j(b,c)`. -/
theorem twisted_d₂_apply (j : G → G → A) :
    inhomogeneousCochains.d (twistedCoefficients ρ) 2 (cochain₂ (A := A) j) =
      cochain₃ (A := A) (twistedCoboundary ρ j) := by
  funext p
  change (inhomogeneousCochains.d (twistedCoefficients ρ) 2).hom _ p = _
  erw [inhomogeneousCochains.d_hom_apply (twistedCoefficients ρ) 2 (cochain₂ (A := A) j) p, Fin.sum_univ_three]
  change Additive.ofMul (ρ (p 0) (j (p 1) (p 2))) +
    ((-1 : ULift.{u} ℤ)^1 • Additive.ofMul (j (p 0 * p 1) (p 2)) +
    (-1 : ULift.{u} ℤ)^2 • Additive.ofMul (j (p 0) (p 1 * p 2)) +
    (-1 : ULift.{u} ℤ)^3 • Additive.ofMul (j (p 0) (p 1))) =
    (Additive.ofMul (ρ (p 0) (j (p 1) (p 2))) + Additive.ofMul (j (p 0) (p 1 * p 2))) -
    (Additive.ofMul (j (p 0 * p 1) (p 2)) + Additive.ofMul (j (p 0) (p 1)))
  simp
  abel

/-- The multiplicative equation is precisely the degree-three cycle condition. -/
theorem twisted_d₃_zero_iff (ω : G → G → G → A) :
    inhomogeneousCochains.d (twistedCoefficients ρ) 3 (cochain₃ (A := A) ω) = 0 ↔
      IsTwistedThreeCocycle ρ ω := by
  let w := fun a b c => Additive.ofMul (ω a b c)
  have atTuple (p : Fin 4 → G) :
      inhomogeneousCochains.d (twistedCoefficients ρ) 3 (cochain₃ (A := A) ω) p = 0 ↔
        ω (p 0 * p 1) (p 2) (p 3) * ω (p 0) (p 1) (p 2 * p 3) =
          ω (p 0) (p 1) (p 2) * ω (p 0) (p 1 * p 2) (p 3) * ρ (p 0) (ω (p 1) (p 2) (p 3)) := by
    change (inhomogeneousCochains.d (twistedCoefficients ρ) 3).hom _ p = _ ↔ _
    erw [inhomogeneousCochains.d_hom_apply (twistedCoefficients ρ) 3 (cochain₃ (A := A) ω) p, Fin.sum_univ_four]
    let a := Additive.ofMul (ρ (p 0) (ω (p 1) (p 2) (p 3)))
    change a + ((-1 : ULift.{u} ℤ)^1 • w (p 0 * p 1) (p 2) (p 3) +
      (-1 : ULift.{u} ℤ)^2 • w (p 0) (p 1 * p 2) (p 3) +
      (-1 : ULift.{u} ℤ)^3 • w (p 0) (p 1) (p 2 * p 3) +
      (-1 : ULift.{u} ℤ)^4 • w (p 0) (p 1) (p 2)) = 0 ↔
      w (p 0 * p 1) (p 2) (p 3) + w (p 0) (p 1) (p 2 * p 3) =
        w (p 0) (p 1) (p 2) + w (p 0) (p 1 * p 2) (p 3) + a
    simp
    constructor <;> intro h <;> abel_nf at h ⊢ <;> grind
  exact ⟨fun h a b c d => (atTuple ![a,b,c,d]).mp (congrFun h _),
    fun h => funext fun p => (atTuple p).mpr (h _ _ _ _)⟩

namespace IsTwistedThreeCocycle
variable {ρ} {ω η : G → G → G → A}

/-- The class `[ω] ∈ H³(G,A)` for the action `ρ`. -/
def cohomologyClass (h : IsTwistedThreeCocycle ρ ω) : groupCohomology (twistedCoefficients ρ) 3 :=
  π _ 3 (cocyclesMk (A := twistedCoefficients ρ) _ ((twisted_d₃_zero_iff ρ ω).mpr h))

/-- Two defects have equal classes precisely when a two-cochain relates them. -/
theorem cohomologyClass_eq_iff (h : IsTwistedThreeCocycle ρ ω) (h' : IsTwistedThreeCocycle ρ η) :
    h.cohomologyClass = h'.cohomologyClass ↔
      ∃ j : G → G → A, ∀ a b c, ω a b c * j (a*b) c * j a b =
        η a b c * ρ a (j b c) * j a (b*c) := by
  unfold cohomologyClass
  erw [cohomologyClass_eq_iff_boundary 2, iCocycles_mk, iCocycles_mk]
  constructor
  · rintro ⟨f,hf⟩
    let j (a b : G) : A := (f ![a,b]).toMul
    have hj : cochain₂ (A := A) j = f := by
      funext p
      exact congrArg f (List.ofFn_inj.mp (by simp [List.ofFn_succ]))
    rw [← hj, twisted_d₂_apply] at hf
    refine ⟨j, fun a b c => ?_⟩
    have eq := congrFun hf ![a,b,c]
    change twistedCoboundary ρ j a b c = ω a b c / η a b c at eq
    rw [mul_assoc, mul_assoc, mul_comm (η a b c)]
    exact div_eq_div_iff_mul_eq_mul.mp eq.symm
  · rintro ⟨j,hj⟩
    refine ⟨cochain₂ (A := A) j, ?_⟩
    rw [twisted_d₂_apply]
    funext p
    change twistedCoboundary ρ j (p 0) (p 1) (p 2) = ω (p 0) (p 1) (p 2) / η (p 0) (p 1) (p 2)
    symm
    apply div_eq_div_iff_mul_eq_mul.mpr
    rw [← mul_assoc, hj, mul_comm _ (η _ _ _), mul_assoc]

/-- The obstruction vanishes exactly when the defect can be removed by a two-cochain. -/
theorem cohomologyClass_eq_zero_iff (h : IsTwistedThreeCocycle ρ ω) :
    h.cohomologyClass = 0 ↔ ∃ j : G → G → A, ∀ a b c,
      ω a b c * j (a*b) c * j a b = ρ a (j b c) * j a (b*c) := by
  have one : IsTwistedThreeCocycle ρ (fun _ _ _ => 1) := by intro a b c d; simp
  have z : one.cohomologyClass = 0 := by
    unfold cohomologyClass
    rw [← map_zero (π (twistedCoefficients ρ) 3).hom]
    apply congrArg
    apply (ModuleCat.mono_iff_injective (iCocycles (twistedCoefficients ρ) 3)).mp inferInstance
    erw [iCocycles_mk, map_zero]
    rfl
  rw [← z, h.cohomologyClass_eq_iff one]
  simp only [one_mul]

end IsTwistedThreeCocycle
/-- Every element of `H³(G,A)` admits a multiplicative representative for this action. -/
theorem exists_twistedThreeCocycle_of_class (ξ : groupCohomology (twistedCoefficients ρ) 3) :
    ∃ (ω : G → G → G → A) (h : IsTwistedThreeCocycle ρ ω), h.cohomologyClass = ξ := by
  let V := twistedCoefficients ρ
  refine groupCohomology_induction_on (A := V) ξ fun z => ?_
  let f := iCocycles V 3 z
  let ω (a b c : G) : A := (f ![a,b,c]).toMul
  have hf : cochain₃ (A := A) ω = f := by
    funext p
    exact congrArg f (List.ofFn_inj.mp (by simp [List.ofFn_succ]))
  have hw : IsTwistedThreeCocycle ρ ω := by
    apply (twisted_d₃_zero_iff ρ ω).mp
    rw [hf, ← inhomogeneousCochains.d_def]
    exact ConcreteCategory.congr_hom ((inhomogeneousCochains V).iCycles_d 3 4) z
  refine ⟨ω, hw, congrArg (π V 3) ?_⟩
  apply (ModuleCat.mono_iff_injective (iCocycles V 3)).mp inferInstance
  exact (iCocycles_mk _ _).trans hf

end CatLib
