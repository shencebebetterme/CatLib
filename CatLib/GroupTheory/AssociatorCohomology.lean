/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 10:12:10 +08:00
-/
module

public import Mathlib.Algebra.Module.ULift
public import CatLib.GroupTheory.SubgroupAlgebraCochain
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-! # Associators in third group cohomology

For an abelian coefficient group with trivial action, the multiplicative pentagon
is the degree-three cycle condition in the inhomogeneous bar complex.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory groupCohomology
universe u
variable {G A : Type u} [Group G] [CommGroup A]

/-- Trivial coefficients A for Hⁿ(G,A), viewed additively over the lifted integers. -/
abbrev trivialAssociatorCoefficients (G A : Type u) [Group G] [CommGroup A] := Rep.trivial (ULift.{u} ℤ) G (Additive A)

/-- Write a two-cochain j(a,b) in the additive bar complex. -/
def cochain₂ (j : G → G → A) (p : Fin 2 → G) : Additive A := .ofMul (j (p 0) (p 1))

/-- Write a three-cochain ω(a,b,c) in the additive bar complex. -/
def cochain₃ (ω : G → G → G → A) (p : Fin 3 → G) : Additive A :=
  .ofMul (ω (p 0) (p 1) (p 2))

/-- In multiplicative notation the bar differential d² sends j to δj. -/
theorem d₂_apply (j : G → G → A) :
    inhomogeneousCochains.d (trivialAssociatorCoefficients G A) 2 (cochain₂ (A := A) j) = cochain₃ (A := A) (associatorCoboundary j) := by
  funext p
  change (inhomogeneousCochains.d (trivialAssociatorCoefficients G A) 2).hom _ p = _
  erw [inhomogeneousCochains.d_hom_apply (trivialAssociatorCoefficients G A) 2 (cochain₂ (A := A) j) p, Fin.sum_univ_three]
  change (Additive.ofMul (j (p 1) (p 2))) + ((-1 : ULift.{u} ℤ)^1 • Additive.ofMul (j (p 0 * p 1) (p 2)) +
    (-1 : ULift.{u} ℤ)^2 • Additive.ofMul (j (p 0) (p 1 * p 2)) +
    (-1 : ULift.{u} ℤ)^3 • Additive.ofMul (j (p 0) (p 1))) = _
  change _ = (Additive.ofMul (j (p 1) (p 2)) + Additive.ofMul (j (p 0) (p 1 * p 2))) -
    (Additive.ofMul (j (p 0 * p 1) (p 2)) + Additive.ofMul (j (p 0) (p 1)))
  simp
  abel

/-- The degree-three differential vanishes exactly when the five associator factors
satisfy the scalar pentagon. -/
theorem d₃_zero_iff (ω : G → G → G → A) :
    inhomogeneousCochains.d (trivialAssociatorCoefficients G A) 3 (cochain₃ (A := A) ω) = 0 ↔
      IsAssociatorCocycle ω := by
  let w := fun a b c => Additive.ofMul (ω a b c)
  have atTuple (p : Fin 4 → G) :
      inhomogeneousCochains.d (trivialAssociatorCoefficients G A) 3 (cochain₃ (A := A) ω) p = 0 ↔
        ω (p 0 * p 1) (p 2) (p 3) * ω (p 0) (p 1) (p 2 * p 3) =
          ω (p 0) (p 1) (p 2) * ω (p 0) (p 1 * p 2) (p 3) * ω (p 1) (p 2) (p 3) := by
    change (inhomogeneousCochains.d (trivialAssociatorCoefficients G A) 3).hom _ p = _ ↔ _
    erw [inhomogeneousCochains.d_hom_apply (trivialAssociatorCoefficients G A) 3 (cochain₃ (A := A) ω) p,
      Fin.sum_univ_four]
    change w (p 1) (p 2) (p 3) + ((-1 : ULift.{u} ℤ)^1 • w (p 0 * p 1) (p 2) (p 3) +
      (-1 : ULift.{u} ℤ)^2 • w (p 0) (p 1 * p 2) (p 3) +
      (-1 : ULift.{u} ℤ)^3 • w (p 0) (p 1) (p 2 * p 3) + (-1 : ULift.{u} ℤ)^4 • w (p 0) (p 1) (p 2)) = 0 ↔
      w (p 0 * p 1) (p 2) (p 3) + w (p 0) (p 1) (p 2 * p 3) =
        w (p 0) (p 1) (p 2) + w (p 0) (p 1 * p 2) (p 3) + w (p 1) (p 2) (p 3)
    simp
    constructor <;> intro h <;> abel_nf at h ⊢ <;> grind
  exact ⟨fun h a b c d => (atTuple ![a,b,c,d]).mp (congrFun h _),
    fun h => funext fun p => (atTuple p).mpr (h _ _ _ _)⟩

/-- The pentagon for ω gives d³ω = 0 in the bar complex. -/
theorem d₃_zero {ω : G → G → G → A} (h : IsAssociatorCocycle ω) :
    inhomogeneousCochains.d (trivialAssociatorCoefficients G A) 3 (cochain₃ (A := A) ω) = 0 :=
  (d₃_zero_iff ω).mpr h

/-- The class [ω] ∈ H³(G,A) of an associator, for the trivial action of G on A. -/
def IsAssociatorCocycle.cohomologyClass {ω : G → G → G → A} (h : IsAssociatorCocycle ω) :
    groupCohomology (Rep.trivial (ULift.{u} ℤ) G (Additive A)) 3 :=
  π (trivialAssociatorCoefficients G A) 3 (cocyclesMk (A := trivialAssociatorCoefficients G A) _ (d₃_zero h))

/-- Two bar-complex cycles give the same class in Hⁿ⁺¹ precisely when their
difference is the differential of an n-cochain. -/
theorem cohomologyClass_eq_iff_boundary {R : Type u} [CommRing R] {V : Rep R G} (n : ℕ)
    (x y : cocycles V (n+1)) :
    π V (n+1) x = π V (n+1) y ↔
      ∃ f : (Fin n → G) → V, inhomogeneousCochains.d V n f =
        iCocycles V (n+1) x - iCocycles V (n+1) y := by
  let K := inhomogeneousCochains V
  let S := ShortComplex.mk _ _ (K.toCycles_comp_homologyπ n (n+1))
  have he := S.exact_of_g_is_cokernel (K.homologyIsCokernel n (n+1) (by simp))
  have hi := (ModuleCat.mono_iff_injective (iCocycles V (n+1))).mp inferInstance
  have hd (f : (Fin n → G) → V) :
      iCocycles V (n+1) (toCocycles V n (n+1) f) = inhomogeneousCochains.d V n f := by
    exact ConcreteCategory.congr_hom (K.toCycles_i n (n+1) |>.trans (inhomogeneousCochains.d_def V n)) f
  rw [← sub_eq_zero, ← map_sub]
  constructor
  · intro h
    obtain ⟨f, hf⟩ := S.moduleCat_exact_iff.mp he (x-y) h
    exact ⟨f, (hd f).symm.trans ((congrArg (iCocycles V (n+1)) hf).trans (map_sub _ x y))⟩
  · rintro ⟨f, hf⟩
    have eq : toCocycles V n (n+1) f = x - y := hi (by rw [hd, hf, map_sub])
    rw [← eq]
    exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ n (n+1)) f

/-- Equality in Mathlib's H³(G,A) is equivalent to ω = η · δj for a two-cochain j. -/
theorem IsAssociatorCocycle.cohomologyClass_eq_iff {ω η : G → G → G → A}
    (hω : IsAssociatorCocycle ω) (hη : IsAssociatorCocycle η) :
    hω.cohomologyClass = hη.cohomologyClass ↔ AssociatorCohomologous ω η := by
  unfold cohomologyClass
  rw [cohomologyClass_eq_iff_boundary 2, iCocycles_mk, iCocycles_mk]
  constructor
  · rintro ⟨f, hf⟩
    let j (a b : G) : A := (f ![a,b]).toMul
    have hj : cochain₂ (A := A) j = f := by
      funext p
      exact congrArg f (List.ofFn_inj.mp (by simp [List.ofFn_succ]))
    refine ⟨j, fun a b c => ?_⟩
    rw [← hj, d₂_apply] at hf
    have eq := congrFun hf ![a,b,c]
    change associatorCoboundary j a b c = ω a b c / η a b c at eq
    simp [eq]
  · rintro ⟨j, hj⟩
    refine ⟨cochain₂ (A := A) j, ?_⟩
    rw [d₂_apply]
    funext p
    change associatorCoboundary j (p 0) (p 1) (p 2) = ω (p 0) (p 1) (p 2) / η (p 0) (p 1) (p 2)
    rw [hj, mul_div_cancel_left]

/-- The constant multiplicative cocycle 1 represents 0 in H³(G,A). -/
theorem cohomologyClass_one (h : IsAssociatorCocycle (fun _ _ _ : G => (1 : A))) :
    h.cohomologyClass = 0 := by
  unfold IsAssociatorCocycle.cohomologyClass
  rw [← map_zero (π (trivialAssociatorCoefficients G A) 3).hom]
  apply congrArg
  apply (ModuleCat.mono_iff_injective (iCocycles (trivialAssociatorCoefficients G A) 3)).mp inferInstance
  rw [iCocycles_mk, map_zero]
  rfl

/-- Each ξ ∈ H³(G,A) has a multiplicative representative ω satisfying the associator pentagon. -/
theorem exists_associatorCocycle_of_class (ξ : groupCohomology (trivialAssociatorCoefficients G A) 3) :
    ∃ (ω : G → G → G → A) (h : IsAssociatorCocycle ω), h.cohomologyClass = ξ := by
  let V := trivialAssociatorCoefficients G A
  refine groupCohomology_induction_on (A := V) ξ fun z => ?_
  let f := iCocycles V 3 z
  let ω (a b c : G) : A := (f ![a,b,c]).toMul
  have hf : cochain₃ (A := A) ω = f := by
    funext p
    exact congrArg f (List.ofFn_inj.mp (by simp [List.ofFn_succ]))
  have hw : IsAssociatorCocycle ω := by
    apply (d₃_zero_iff ω).mp
    rw [hf, ← inhomogeneousCochains.d_def]
    exact ConcreteCategory.congr_hom ((inhomogeneousCochains V).iCycles_d 3 4) z
  refine ⟨ω, hw, congrArg (π V 3) ?_⟩
  apply (ModuleCat.mono_iff_injective (iCocycles V 3)).mp inferInstance
  exact (iCocycles_mk _ _).trans hf

/-- A multiplication cochain ψ with dψ = (ω|H)⁻¹ exists iff [ω|H] = 0. -/
theorem exists_subgroupAlgebraCochain_iff {ω : G → G → G → A} (hω : IsAssociatorCocycle ω) (H : Subgroup G) :
    (∃ ψ : H → H → A, IsSubgroupAlgebraCochain ω H ψ) ↔
      (hω.comap H.subtype).cohomologyClass = 0 := by
  let h₁ : IsAssociatorCocycle (fun _ _ _ : H => (1 : A)) := by intro a b c d; simp
  rw [← cohomologyClass_one h₁, eq_comm, h₁.cohomologyClass_eq_iff]
  exact exists_congr fun ψ => isSubgroupAlgebraCochain_iff_gauge H ψ

end CatLib
