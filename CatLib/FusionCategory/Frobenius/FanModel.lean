/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 04:25:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdjacentFans
public import CatLib.FusionCategory.Frobenius.NormalCharacter
public import CatLib.FusionCategory.Frobenius.QuasiDeterminant
public import CatLib.FusionCategory.Frobenius.RankOneModel

/-! # Integral models from a single irreducible motion -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Module ArtinBraid Sphere ColoredBraid OrderedCover Motion Constituent
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {I : Type*} {n : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (stabilizer w) V)
    {p q : Fin (n+1)}

theorem integralModel_of_moving_character (irr : ρ.IsIrreducible)
    (quasi : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (gap : Gap p q)
    (simple : Representation.IsIrreducible ((ordered ρ).comp (moving w p q).subtype))
    (ic : IntegralCharacter ((ordered ρ).comp (moving w p q).subtype)) : IntegralModel ρ := by
  have := normal w gap
  have : Group.FG (moving w p q) := (Group.fg_iff_subgroup_fg _).mpr
    ((Subgroup.fg_iff _).mpr ⟨_,rfl,Set.finite_range (step w p q)⟩)
  have det (g : Pure w) : IsIntegral ℤ (LinearMap.det (ordered ρ g)) :=
    finite_character (LinearMap.det.comp ρ) (quasi_finite_determinant ρ quasi) g.val
  have pure := integral_of_normal _ _ simple det ic
  have ss := Boundary.normal_restriction ρ (Pure w) (inferInstance : ρ.IsSemisimpleRepresentation)
  have fg : Group.FG (Pure w) := (Group.fg_iff_subgroup_fg _).mpr
    ((Subgroup.fg_iff _).mpr ⟨_,(intervalGenerators_kernel w).symm,intervalGenerators_finite w⟩)
  obtain ⟨L,fin,full,stable⟩ := (stableSpan_iff_character _).mpr pure
  exact integralModel_of_stableSpan irr (stableSpan_of_kernel ρ (perm w) L fin full
    (fun g hg => stable ⟨g,hg⟩))

theorem integralModel_of_fans (irr : ρ.IsIrreducible)
    (quasi : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (gap : Gap p q)
    (simple : Representation.IsIrreducible ((ordered ρ).comp (moving w p q).subtype))
    (rank : FanReflections (ordered ρ) p q) : IntegralModel ρ :=
  integralModel_of_moving_character ρ irr quasi gap simple
    (moving_character ρ gap quasi rank)

end CatLib.Frobenius.External
