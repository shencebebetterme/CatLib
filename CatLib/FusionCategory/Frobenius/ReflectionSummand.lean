/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 04:31:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.NormalReflection
public import CatLib.FusionCategory.Frobenius.FanModel
public import CatLib.FusionCategory.Frobenius.PrimeMotion
public import CatLib.FusionCategory.Frobenius.ProjectiveScalar

/-! # Restricting the motion test to simple ordered summands -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Module ArtinBraid Sphere ColoredBraid OrderedCover Constituent RankOneUpdate
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]

theorem finite_line_of_sub (σ : Representation ℂ G V) (U : Subrepresentation σ)
    (h : FiniteLineOrbit U.toRepresentation) : FiniteLineOrbit σ := by
  obtain ⟨v,nz,fin⟩ := h
  refine ⟨v.val,fun e => nz (Subtype.ext e),(fin.image (Submodule.map U.toSubmodule.subtype)).subset ?_⟩
  rintro _ ⟨g,rfl⟩
  refine ⟨_,Set.mem_range_self g,?_⟩
  change ((Submodule.span ℂ {v}).map (U.toRepresentation g)).map U.toSubmodule.subtype =
    (Submodule.span ℂ {v.val}).map (σ g)
  rw [Submodule.map_span,Submodule.map_span,Submodule.map_span,Set.image_singleton,
    Set.image_singleton,Set.image_singleton]
  rfl

variable [FiniteDimensional ℂ V]

theorem character_on_sub (σ : Representation ℂ G V) (U : Subrepresentation σ)
    (N : Subgroup G) (ic : IntegralCharacter (σ.comp N.subtype)) :
    IntegralCharacter (U.toRepresentation.comp N.subtype) := by
  intro g
  have spec (x : ℂ) (hx : End.HasEigenvalue (U.toRepresentation g.val) x) : IsIntegral ℤ x := by
    apply isIntegral_eigenvalue_of_integral_traces (σ g.val)
    · intro m _
      rw [← map_pow]
      exact ic (g^m)
    obtain ⟨v,hv,nz⟩ := hx.exists_hasEigenvector
    apply End.hasEigenvalue_of_hasEigenvector (x := v.val)
    exact ⟨End.mem_eigenspace_iff.mpr (congrArg Subtype.val (End.mem_eigenspace_iff.mp hv)),
      fun e => nz (Subtype.ext e)⟩
  change IsIntegral ℤ (LinearMap.trace ℂ U.toSubmodule (U.toRepresentation g.val))
  simpa only [pow_one] using trace_pow_isIntegral_of_integral_eigenvalues _ spec 1

namespace Motion

variable {I : Type*} {n : ℕ} {w : Fin n → I} (σ : Representation ℂ (Pure w) V)
local notation "F" => Fin (n+1)

omit [FiniteDimensional ℂ V] in
theorem motion_exists [Nontrivial V] (infinite : ¬ FiniteLineOrbit σ) :
    ∃ p q : F, Gap p q ∧ ∃ i, ¬ Scalar (σ (step w p q i)) := by
  by_contra! all
  have eq (x y : F) (xy : x ≤ y) : projectiveAction σ (chord w x y) = 1 := by
    induction len : y.val - x.val generalizing y with
    | zero =>
      have e : y = x := by omega
      subst y
      have h : chord w x x = 1 := by
        apply Subtype.ext
        rw [val w le_rfl]
        apply Subtype.ext
        rw [Hexagon.loop_val le_rfl (Nat.le_of_lt_succ x.isLt),Nat.sub_self]
        rfl
      rw [h,map_one]
    | succ m ih =>
      let z : F := ⟨y.val-1,by omega⟩
      have e : y.val = z.val+1 := by dsimp [z]; omega
      rw [← (projective_eq σ).mpr (all z y (gap_next e) x)]
      exact ih z (by omega) (by omega)
  have ker : ⊤ ≤ (projectiveAction σ).ker := generated w (fun x y h => eq x y h.le)
  obtain ⟨v,nz⟩ := exists_ne (0 : V)
  apply infinite
  apply Diagonal.line_orbit σ (1 : Pure w →* Unit) v nz
  intro g _
  obtain ⟨c,hc⟩ := (projective_one σ).mp (ker (Subgroup.mem_top g))
  exact ⟨c,by rw [hc,LinearMap.smul_apply,End.one_apply]⟩

theorem simple_motion_exists [Nontrivial V] (irr : σ.IsIrreducible)
    (infinite : ¬ FiniteLineOrbit σ) (rank : ∀ x y, MeetsPlanes (σ (chord w x y))) :
    ∃ p q : F, Gap p q ∧ Representation.IsIrreducible (σ.comp (moving w p q).subtype) := by
  obtain ⟨p,q,gap,i,bad⟩ := motion_exists σ infinite
  have := normal w gap
  have gen : Subgroup.closure {g | MeetsPlanes (σ g)} = ⊤ :=
    top_unique (generated w fun x y _ => Subgroup.subset_closure (rank x y))
  exact ⟨p,q,gap,normal_of_planes σ gen irr _ infinite (member w i) bad⟩

end Motion
end CatLib.Frobenius.External
