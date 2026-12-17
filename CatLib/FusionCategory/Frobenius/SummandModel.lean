/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 03:22:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TailSection
public import CatLib.FusionCategory.Frobenius.CommutingRigidity
public import CatLib.FusionCategory.Frobenius.ProjectiveCover
public import Mathlib.GroupTheory.Schreier

/-! # Arithmetic descent to an active prefix in arbitrary rank -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Module ArtinBraid BraidPadding Sphere ColoredBraid Disk Disk.Mask RankOneUpdate OrderedCover Constituent
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]

theorem quasi_subrepresentation {σ : Representation ℂ G V} (U : Subrepresentation σ)
    {g : G} (q : QuasiUnipotent σ g) : QuasiUnipotent U.toRepresentation g := by
  obtain ⟨m,hm,k,hk⟩ := q
  refine ⟨m,hm,k,?_⟩
  have pow (i : ℕ) (v : U.toSubmodule) :
      (((U.toRepresentation (g^m) - 1)^i) v).val = ((σ (g^m) - 1)^i) v.val := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ',pow_succ' _ i,End.mul_apply,End.mul_apply,← ih]
      rfl
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  rw [pow,hk]
  rfl

theorem periodic_subrepresentation {σ : Representation ℂ G V} (U : Subrepresentation σ)
    {g : G} (p : Periodic σ g) : Periodic U.toRepresentation g := by
  obtain ⟨m,hm,e⟩ := p
  refine ⟨m,hm,LinearMap.ext fun v => Subtype.ext ?_⟩
  change σ (g^m) v.val = v.val
  rw [e,End.one_apply]

theorem stabilizer_fg {I : Type*} {n : ℕ} (w : Fin n → I) : Group.FG (stabilizer w) := by
  have : Group.FG (GroupOn n) := Group.fg_iff.mpr
    ⟨Set.range (generator n),by rw [generator,PresentedGroup.closure_range_of],Set.finite_range _⟩
  have : (stabilizer w).FiniteIndex := Subgroup.finiteIndex_of_le (pure_le_stabilizer w)
  infer_instance

namespace Profile

variable {I : Type*} {n k : ℕ} {w : Fin n → I} [FiniteDimensional ℂ V]
    (h : k ≤ n) (ρ : Representation ℂ (stabilizer w) V)
    (tail : Tail ρ k) (active : Active ρ k) (irr : ρ.IsIrreducible)

include tail active irr

theorem rigid_atom (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ)))
    (U : Subrepresentation (restrict ρ h)) (a : IsAtom U) :
    Parabolic (twists (stabilizer (colors h w)))
      (Rep.of (U.toRepresentation.linHom U.toRepresentation)) := by
  let keep := preserved h ρ tail active
  have c : StrandDescent.Commuting ρ (Mask.project h w keep) (sectionMap h w) :=
    ⟨retract h w keep,commute_kernel h ρ tail keep⟩
  have : Nontrivial U.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr
    (fun e => a.1 (Subrepresentation.toSubmodule_injective e))
  obtain ⟨P,left,proj⟩ := Constituent.split (c.semisimple irr) U
  let d : StrandDescent.Summand ρ (sectionMap h w) U.toRepresentation :=
    ⟨U.toSubmodule.subtype,P,left,fun _ _ => rfl,proj⟩
  exact d.rigid c irr (irreducible_of_atom a)
    (fun g hg => cut_disk (first h) (show DiskTwist g.val from hg)) rig

theorem model_of_atoms (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (dim : 0 < finrank ℂ V)
    (test : ∀ U : Subrepresentation (restrict ρ h), IsAtom U → IntegralModel U.toRepresentation) :
    IntegralModel ρ := by
  let keep := preserved h ρ tail active
  have c : StrandDescent.Commuting ρ (Mask.project h w keep) (sectionMap h w) :=
    ⟨retract h w keep,commute_kernel h ρ tail keep⟩
  apply StrandDescent.model_of_stable_cover ρ (sectionMap h w) _ irr q _ dim
  · intro g pg
    refine ⟨shrink h w ⟨g,pg⟩,(projective_one ρ).mp ?_⟩
    rw [map_mul,map_inv]
    exact mul_inv_eq_one.mpr (factor h ρ tail ⟨g,pg⟩)
  have ss : (restrict ρ h).IsSemisimpleRepresentation := c.semisimple irr
  have := stabilizer_fg (colors h w)
  apply (stableSpan_iff_character (restrict ρ h)).mpr
  intro g
  suffices ∀ μ, End.HasEigenvalue (restrict ρ h g) μ → IsIntegral ℤ μ by
    simpa only [pow_one] using trace_pow_isIntegral_of_integral_eigenvalues _ this 1
  intro μ he
  obtain ⟨U,a,e⟩ := eigenvalue_on_atom ss he
  exact (test U a).stableSpan.integral g e

end Profile
end CatLib.Frobenius.External
