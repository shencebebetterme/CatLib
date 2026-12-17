/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:16:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FourNonscalar
public import CatLib.FusionCategory.Frobenius.BalancedChord

/-! # Rank-three integrality without scalar proper intervals

For five or more strands the commutations of disjoint and nested
intervals already force every twist to be scalar plus rank at most one.
No rigidity hypothesis is used in this case.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Module ArtinBraid BraidPadding Sphere ColoredBraid Disk Disk.Intervals RankOneUpdate
  Constituent OrderedCover Hexagon
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I : Type*} {n : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (stabilizer w) V)
local notation "T" => (fun i j => ρ (Hexagon.loop w i j))

/-- In rank three a remaining scalar interval may be taken to cut off
two marked points on the sphere as soon as there are six strands. -/
def ScalarObstruction : Prop :=
  ∃ i j, Chords.Proper n i j ∧ (n ≤ 5 ∨ j = i+2 ∨ j-i = n-1) ∧ Scalar (T i j)

theorem diagram_of_required {diameters : Prop} [Nontrivial V] (irr : (ordered ρ).IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (ns : ∀ i j, Chords.Required n i j diameters → ¬ Scalar (T i j)) :
    Chords.Diagram n T diameters where
  cross i j a b ij jn ab bn nc := by
    by_contra no
    unfold Chords.Cross at no
    apply nc
    by_cases e : j ≤ a ∨ i ≤ a ∧ b ≤ j
    · exact congrArg Units.val (apart ρ.toHomUnits ij jn ab bn e).eq
    exact congrArg Units.val (apart ρ.toHomUnits ab bn ij jn (by omega)).symm.eq
  moves i j h := by
    by_contra! none
    apply ns i j h
    apply scalar_of_interval_central ρ irr q
    rintro g ⟨a,b,bn,eq⟩
    have same : g = Hexagon.loop w a (a+b) := by
      apply Subtype.ext
      rw [loop_val (by omega) bn,Nat.add_sub_cancel_left,eq]
    rw [same]
    exact (none a _ (by omega) bn).symm

theorem interval_diagram [Nontrivial V] (irr : (ordered ρ).IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g) (ns : ¬ ScalarObstruction ρ) :
    Chords.Diagram n T :=
  diagram_of_required ρ irr q fun i j h e =>
    ns ⟨i,j,h.1,h.2.imp_left (fun t => t.1.le),e⟩

theorem reflections_of_no_regular (irr : (ordered ρ).IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g) (dim : finrank ℂ V = 3)
    (avoid : ∀ i j, Chords.Proper n i j → ¬ Regular (T i j)) : IntervalReflections ρ := by
  let := Module.nontrivial_of_finrank_pos (show 0 < finrank ℂ V by omega)
  intro g hg
  have cycl := Reflection.quasi_cyclotomic ρ (q g (intervalGenerators_twist w hg))
  by_cases s : Scalar (ρ g)
  · obtain ⟨z,hz⟩ := s
    obtain ⟨v,nv⟩ := exists_ne (0 : V)
    obtain ⟨m,hm,e⟩ := (cycl z v nv (by rw [hz]; rfl)).exists_pow_eq_one
    exact ⟨z,m,0,0,hm,e,by simp [hz]⟩
  obtain ⟨i,l,h,e⟩ := hg
  have proper : Chords.Proper n i (i+l) := by
    by_cases small : l ≤ 1
    · have t : g = 1 := by
        apply Subtype.ext
        rw [← e]
        rcases (by omega : l = 0 ∨ l = 1) with rfl|rfl
        · rfl
        rw [twist_one]; rfl
      exact (s ⟨1,by rw [t,map_one,one_smul]⟩).elim
    by_cases full : l = n
    · exfalso
      apply s
      apply scalar_of_interval_central ρ irr q
      rintro y ⟨j,m,le,f⟩
      apply Commute.map
      apply Subtype.ext
      rw [Subgroup.coe_mul,Subgroup.coe_mul,← e,← f]
      exact (nested (strand_artin n) _ _ _ _ h (by omega) (by omega)).symm.eq
    exact ⟨by omega,h,by omega⟩
  have same : g = Hexagon.loop w i (i+l) := by
    apply Subtype.ext
    rw [loop_val (by omega) h,Nat.add_sub_cancel_left,e]
  by_contra bad
  apply avoid _ _ proper
  dsimp only
  rw [← same]
  exact ⟨small_centralizer dim.le cycl bad,fun _ _ u v =>
    regular_commute dim.le cycl s bad u.symm v.symm⟩

theorem reflections_of_nonscalar (irr : (ordered ρ).IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (dim : finrank ℂ V = 3) (big : 4 ≤ n) (ns : ¬ ScalarObstruction ρ) :
    IntervalReflections ρ := by
  rcases big.eq_or_lt with e|hn
  · subst n
    apply FourStrands.reflections ρ irr q dim
    rintro ⟨i,j,h,k,l,s⟩
    exact ns ⟨i,j,⟨h,k,l⟩,.inl (by decide),s⟩
  let := Module.nontrivial_of_finrank_pos (show 0 < finrank ℂ V by omega)
  exact reflections_of_no_regular ρ irr q dim fun _ _ h =>
    (interval_diagram ρ irr q ns).not_regular hn h

/-- For any coloring and any number of strands at least four, rank
three needs no arithmetic test if every proper interval is nonscalar.
For six or more strands it suffices to test short diagonals. -/
theorem integralModel_rank_three_nonscalar (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (dim : finrank ℂ V = 3) (big : 4 ≤ n) (ns : ¬ ScalarObstruction ρ) : IntegralModel ρ := by
  by_cases simple : (ordered ρ).IsIrreducible
  · exact integralModel_rank_three_reflections ρ irr q
      (reflections_of_nonscalar ρ simple q dim big ns) dim.le
  exact integralModel_of_reducible ρ irr q simple (.inl (by omega))

end CatLib.Frobenius.External
