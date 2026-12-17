/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:51:06 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.SkewIndependence
public import CatLib.RepresentationTheory.OrientedBrauer.Spanning
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! # The matching basis for arbitrary source and target

Bend the input strands to the right of the output. For the general
linear presentation this pairs opposite colors. For the orthogonal and
symplectic presentations all colors agree. The same basis works at
integral and nonintegral circle parameters, including in characteristic two.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

instance (d : Bool → Bool) (l : List Bool) : Finite (Matching d l) :=
  Finite.of_injective Matching.pattern Matching.pattern_injective

section
universe u
variable {k : Type u} [CommRing k] {t : k} {σ : Option k} (X Y : Word t σ)

/-- The ordered boundary after moving inputs across the Hom adjunction. -/
def boundary : List Bool := prepend σ (Y ⊗ Xᘁ).boundary []

/-- Bend each input into an output, then flatten the result into a row. -/
def bend : (X ⟶ Y) ≃ₗ[k] (𝟙_ (Word t σ) ⟶ word t σ (boundary X Y)) :=
  (Linear.homCongr k (λ_ X).symm (Iso.refl Y)).trans
    ((tensorRightHomLinearEquiv k (𝟙_ _) X Xᘁ Y).trans
      (Linear.homCongr k (Iso.refl _) (rowIso (Y ⊗ Xᘁ))))

/-- A matching of the bent boundary viewed as a morphism from X to Y. -/
def normalForm (a : Matching (dualColor σ) (boundary X Y)) : X ⟶ Y :=
  (bend X Y).symm (a.value t σ)

@[simp] theorem bend_normalForm (a : Matching (dualColor σ) (boundary X Y)) :
    bend X Y (normalForm X Y a) = a.value t σ :=
  (bend X Y).apply_symm_apply _

theorem normalForm_span : Submodule.span k (Set.range (normalForm X Y)) = ⊤ := by
  let e := (bend X Y).symm
  change Submodule.span k (Set.range (e.toLinearMap ∘ Matching.value t σ)) = ⊤
  rw [Set.range_comp, ← Submodule.map_span]
  change Submodule.map _ (cups t σ (prepend σ (Y ⊗ Xᘁ).boundary [])) = ⊤
  rw [cups_top, Submodule.map_top]
  exact e.range

/-- Finiteness of Hom holds already for coefficients in a commutative ring. -/
instance homFinite : Module.Finite k (X ⟶ Y) := by
  apply Module.Finite.of_fg_top
  rw [← normalForm_span X Y]
  exact Submodule.fg_span (Set.finite_range _)

end

variable {k : Type} [Field k] {t : k} {σ : Option k} (X Y : Word t σ)

/-- The three standard presentations have no extra relations among matchings. -/
theorem Matching.independent (t : k) (σ : Option k) (l : List Bool)
    (h : σ = none ∨ σ = some 1 ∨ σ = some (-1)) :
    LinearIndependent k (Matching.value t σ (l := l)) := by
  rcases h with rfl | rfl | rfl
  · exact value_linearIndependent t none l (by simp)
  · exact value_linearIndependent t (some 1) l (fun _ => rfl)
  · exact skew_linearIndependent t l

theorem normalForm_linearIndependent (h : σ = none ∨ σ = some 1 ∨ σ = some (-1)) :
    LinearIndependent k (normalForm X Y) :=
  (Matching.independent t σ (boundary X Y) h).map' (bend X Y).symm.toLinearMap
    (LinearMap.ker_eq_bot.mpr (bend X Y).symm.injective)

/-- A basis of all morphisms indexed by matchings of the oriented boundary. -/
def matchingBasis (h : σ = none ∨ σ = some 1 ∨ σ = some (-1)) :
    Module.Basis (Matching (dualColor σ) (boundary X Y)) k (X ⟶ Y) :=
  Module.Basis.mk (normalForm_linearIndependent X Y h) (normalForm_span X Y).ge

@[simp] theorem matchingBasis_apply (h : σ = none ∨ σ = some 1 ∨ σ = some (-1))
    (a : Matching (dualColor σ) (boundary X Y)) :
    matchingBasis X Y h a = normalForm X Y a :=
  Module.Basis.mk_apply _ _ _

theorem finrank_hom (h : σ = none ∨ σ = some 1 ∨ σ = some (-1)) :
    Module.finrank k (X ⟶ Y) = Nat.card (Matching (dualColor σ) (boundary X Y)) :=
  Module.finrank_eq_nat_card_basis (matchingBasis X Y h)

/-- In the general linear case every edge joins opposite colors. -/
abbrev glBasis (X Y : Word t none) := matchingBasis X Y (.inl rfl)

/-- The ordinary Brauer basis for a symmetric form. -/
abbrev orthogonalBasis (X Y : Word t (some 1)) := matchingBasis X Y (.inr (.inl rfl))

/-- The signed Brauer basis for an alternating form. -/
abbrev symplecticBasis (X Y : Word t (some (-1))) := matchingBasis X Y (.inr (.inr rfl))

end CatLib.OrientedBrauer
