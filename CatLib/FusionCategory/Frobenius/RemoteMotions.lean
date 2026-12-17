/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 05:37:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MotionCover
public import CatLib.FusionCategory.Frobenius.ReducedTraces

/-! # Integral models with one exceptional interval

Only the motions whose two bounding cuts avoid the chosen chord
need integral characters, provided every transverse pair at that
chord has at least one scalar plus rank-one operator.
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
local notation "F" => Fin (n+1)
local notation "T" => chord w
local notation "σ" => ordered ρ
local notation "Z" => chord w 0 (Fin.last n)
local notation "tr" => LinearMap.trace ℂ V

private theorem pair_character (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    {x y u v : F} (r : ScalarPlusRankOne (σ (T u v))) :
    IntegralCharacter ((σ).comp (Subgroup.closure ({Z,T x y,T u v} : Set (Pure w))).subtype) := by
  have twist (i j : F) := q _ (intervalGenerators_twist w (chord_interval i j))
  have pure (i j : F) : QuasiUnipotent (σ) (T i j) := by
    obtain ⟨m,hm,h⟩ := twist i j
    exact ⟨m,hm,h⟩
  apply integral_on_closure
  · intro g hg
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
    rcases hg with rfl|rfl|rfl <;> exact pure _ _
  apply trace_of_connected
  intro l hl con
  have cover (g) (hg : g ∈ l) : g = Z ∨ g = T x y ∨ g = T u v := hl g hg
  by_cases c : Z ∈ l
  · have comm (g) (hg : g ∈ l) : Commute Z g := by
      rcases cover g hg with rfl|rfl|rfl
      · exact Commute.refl _
      all_goals
        apply separated
        unfold Apart
        simp only [Fin.lt_def,Fin.val_min,Fin.val_max,Fin.val_zero,Fin.val_last]
        omega
    rw [constant_word con c comm,map_pow]
    exact trace_pow_isIntegral_of_integral_eigenvalues _ (fun _ => (pure _ _).integral) _
  have p : QuasiUnipotent (σ) (T x y * T u v) := by
    obtain ⟨m,hm,h⟩ := quasi_product q (intervalGenerators_pair w
      (chord_interval x y) (chord_interval u v))
    exact ⟨m,hm,h⟩
  apply trace_pair_quasi (σ) (pure x y) (pure u v) r p
  intro g hg
  exact (cover g hg).resolve_left fun e => c (e ▸ hg)

theorem integralModel_of_remote (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g) {x y : F} (xy : x < y)
    (pair : ∀ u v, Between x y u → Outside x y v →
      ScalarPlusRankOne (σ (T x y)) ∨ ScalarPlusRankOne (σ (T u v)))
    (test : ∀ p r, Gap p r → Away x y p → Away x y r →
      IntegralCharacter ((σ).comp (moving w p r).subtype)) : IntegralModel ρ := by
  obtain ⟨u,v,good,gen⟩ := cover_pair w xy
  let K := Subgroup.closure ({Z,T x y,T u v} : Set (Pure w))
  have : Group.FG K := (Group.fg_iff_subgroup_fg _).mpr
    ((Subgroup.fg_iff _).mpr ⟨_,rfl,by simp⟩)
  have r : ScalarPlusRankOne (σ (T x y)) ∨ ScalarPlusRankOne (σ (T u v)) := by
    rcases good with ⟨a,b⟩|rfl
    · exact pair u v a b
    right
    rw [chord_same,map_one]
    exact ⟨1,1,0,0,by simp,by simp,by simp⟩
  have base : IntegralCharacter ((σ).comp K.subtype) := by
    rcases r with r|r
    · unfold K
      rw [Set.pair_comm (T x y)]
      exact pair_character ρ q r
    exact pair_character ρ q r
  have fg (p r : F) : Group.FG (moving w p r) := (Group.fg_iff_subgroup_fg _).mpr
    ((Subgroup.fg_iff _).mpr ⟨_,rfl,Set.finite_range (step w p r)⟩)
  obtain ⟨L,fin,full,stable⟩ := stableSpan_of_product (σ) K base
    (fun a : Remote x y => moving w a.val.1 a.val.2)
    (fun a => normal w a.property.1) (fun _ => fg _ _) gen
    (fun a => test _ _ a.property.1 a.property.2.1 a.property.2.2)
  exact integralModel_of_stableSpan irr (stableSpan_of_kernel ρ (perm w) L fin full
    (fun g hg => stable ⟨g,hg⟩))

theorem integralModel_of_remote_gap (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g) {x y : F} (gap : Gap x y)
    (test : ∀ p r, Gap p r → Away x y p → Away x y r →
      IntegralCharacter ((σ).comp (moving w p r).subtype)) : IntegralModel ρ := by
  rcases gap with ⟨e,g⟩|⟨e,g⟩
  · apply integralModel_of_remote ρ irr q e _ test
    intro u v h _
    exact False.elim ((g u).elim (not_le.mpr h.1) (not_le.mpr h.2))
  apply integralModel_of_remote ρ irr q e _ (fun p r a b c => test p r a b.symm c.symm)
  intro u v _ h
  exact False.elim (h.elim (not_lt.mpr (g v).2) (not_lt.mpr (g v).1))

/-- All ranks, all colorings and no rigidity hypothesis. At most one chord
can fail the reflection condition. -/
theorem integralModel_one_exception (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g) {x y : F} (xy : x < y)
    (rank : ∀ p, Away x y p → ∀ t, ScalarPlusRankOne (σ (T p t))) : IntegralModel ρ := by
  apply integralModel_of_remote ρ irr q xy
  · intro u v hu _
    exact .inr (rank u ⟨hu.1.ne',hu.2.ne⟩ v)
  intro p r g a b
  exact moving_character ρ g q (fun t => ⟨rank p a t,rank r b t⟩)

end CatLib.Frobenius.External
