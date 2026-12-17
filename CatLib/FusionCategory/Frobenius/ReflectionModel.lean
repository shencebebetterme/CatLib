/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 04:32:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ReflectionSummand
public import CatLib.FusionCategory.Frobenius.SummandModel

/-! # Choosing one motion for each simple ordered summand

When every generating operator takes some nonzero vector of each
plane back into that plane, a nonscalar motion acts irreducibly
on the summand, provided no line has finite orbit.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Module ArtinBraid Sphere ColoredBraid OrderedCover Constituent RankOneUpdate Motion
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {I : Type*} {n : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (stabilizer w) V)

theorem integralModel_of_motion_tests (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (infinite : ¬ FiniteLineOrbit ρ)
    (planes : ∀ x y, MeetsPlanes (ordered ρ (chord w x y)))
    (test : ∀ U : Subrepresentation (ordered ρ), IsAtom U →
      ∀ x y, Gap x y → Representation.IsIrreducible (U.toRepresentation.comp (moving w x y).subtype) →
      IntegralCharacter (U.toRepresentation.comp (moving w x y).subtype)) :
    IntegralModel ρ := by
  refine integral_of_components ρ irr ?_
  intro U atU
  have := stabilizer_fg (id : Fin n → Fin n)
  apply (integralModel_iff_character _ (OrderedCover.simple ρ U atU)).mpr
  have nz : U.toSubmodule ≠ ⊥ := fun h => atU.1 (bot_unique fun x hx =>
    show x ∈ (⊥ : Submodule ℂ V) from h ▸ (show x ∈ U.toSubmodule from hx))
  have := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp nz))
  have inf : ¬ FiniteLineOrbit U.toRepresentation :=
    fun h => infinite (finite_line_of_kernel ρ (perm w) (finite_line_of_sub _ U h))
  obtain ⟨x,y,gap,simple⟩ := simple_motion_exists U.toRepresentation (irreducible_of_atom atU)
    inf (fun i j => (planes i j).restrict U.toSubmodule.subtype U.toSubmodule.subtype_injective
      (fun _ => rfl))
  have := normal w gap
  have : Group.FG (moving w x y) := (Group.fg_iff_subgroup_fg _).mpr
    ((Subgroup.fg_iff _).mpr ⟨_,rfl,Set.finite_range (step w x y)⟩)
  have det (g : Pure w) : IsIntegral ℤ (LinearMap.det (U.toRepresentation g)) := by
    obtain ⟨b,rfl⟩ := onto w g
    exact finite_character (LinearMap.det.comp (component ρ U))
      (quasi_finite_determinant _ (component_quasi ρ U q)) b
  have ic := integral_of_normal U.toRepresentation _ simple det
    (test U atU x y gap simple)
  exact fun b => ic (lift w b)

end CatLib.Frobenius.External
