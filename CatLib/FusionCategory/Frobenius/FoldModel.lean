/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 03:33:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FoldKernel
public import CatLib.FusionCategory.Frobenius.RigidRankThree

/-! # Integral models on four strands with an inactive mark -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Module ArtinBraid BraidPadding Sphere ColoredBraid Disk Disk.Intervals RankOneUpdate
  Constituent OrderedCover Hexagon FourStrands Profile
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I : Type*} {w : Fin 4 → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (stabilizer w) V)
    (irr : ρ.IsIrreducible) (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ)))

include irr q rig

theorem integralModel_four_inactive (off : Motion.Inactive ρ)
    (fold : (∃ i, ∀ j, w j = w i → j = i) ∨ ((ordered ρ).IsIrreducible ∧ Odd (finrank ℂ V))) :
    IntegralModel ρ := by
  by_cases active : Active ρ 4
  case neg =>
    apply integralModel_three_active ρ _ irr q rig
    have sub : support ρ ⊂ Finset.range 4 := by
      refine ⟨Finset.filter_subset _ _,fun eq => active ?_⟩
      intro i hi
      exact (Finset.mem_filter.mp (show i ∈ support ρ from eq (Finset.mem_range.mpr hi))).2
    have lt := Finset.card_lt_card sub
    rw [Finset.card_range] at lt
    omega
  by_cases low : finrank ℂ V ≤ 3
  · exact integralModel_through_three ρ irr q rig low
  have dim : 0 < finrank ℂ V := by omega
  let := Module.nontrivial_of_finrank_pos dim
  obtain ⟨f,fac⟩ := Forget.fold_pure ρ (outside ρ active off)
  obtain ⟨r⟩ := Forget.retract (w := w) (j := none) (fun _ => rfl)
  have sc (g : stabilizer w) (hg : r.p g = 1) : Scalar (ρ g) := by
    rcases fold with one|⟨simple,odd⟩
    · have a := r.cut_kernel g hg
      have p := Forget.pure_of_singleton one g a
      have e : Forget.restrictPure w none ⟨g,p⟩ = 1 := Subtype.ext a
      exact (projective_one ρ).mp ((fac ⟨g,p⟩).trans (by rw [e,map_one]))
    exact Forget.kernel_scalar_odd ρ simple q odd fac r g hg
  apply Forget.ascend r ρ sc irr q _ dim
  apply integralModel_three_quasi _ (Forget.descend_simple r ρ sc irr) _
    (Forget.descend_rigid r ρ sc rig)
  intro g hg
  obtain ⟨m,hm,t⟩ := q _ (r.lift_disk g hg)
  refine ⟨m,hm,?_⟩
  change IsNilpotent (ρ (r.s (g^m)) - 1)
  rw [map_pow]
  exact t

/-- In prime rank a scalar proper interval forces integrality for every coloring. -/
theorem integralModel_four_prime_scalar (prime : (finrank ℂ V).Prime) (sc : ProperScalar ρ) :
    IntegralModel ρ := by
  by_cases low : finrank ℂ V ≤ 3
  · exact integralModel_through_three ρ irr q rig low
  by_cases simple : (ordered ρ).IsIrreducible
  case neg => exact integralModel_of_reducible ρ irr q simple (.inr prime)
  by_cases line : FiniteLineOrbit ρ
  · have := stabilizer_fg w
    exact integralModel_of_finite_line ρ irr q rig line
  obtain ⟨i,j,h,l,t,s⟩ := sc
  exact integralModel_four_inactive ρ irr q rig
    (Motion.inactive_of_short ρ simple prime line (by decide) l (i := i) (by omega) s)
    (.inr ⟨simple,prime.odd_of_ne_two (by omega)⟩)

end CatLib.Frobenius.External
