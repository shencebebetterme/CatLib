/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 05:47:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ShortExceptions
public import CatLib.FusionCategory.Frobenius.CommutingSection
public import CatLib.FusionCategory.Frobenius.DiskCentral
public import CatLib.FusionCategory.Frobenius.IntervalInfinity

/-! # Necessary exceptional chords for failure of integrality -/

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

def Exceptional (i j : F) := ¬ ScalarPlusRankOne (ordered ρ (chord w i j))

theorem exceptional_proper (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g) {i j : F}
    (bad : Exceptional ρ i j) : i ≠ j ∧ ¬ Gap i j ∧ ¬ Gap j i := by
  have one : ScalarPlusRankOne ((1 : End ℂ V)) := ⟨1,1,0,0,by simp,by simp,by simp⟩
  have nz : T i j ≠ 1 := by
    intro eq
    apply bad
    rw [eq,map_one]
    exact one
  have edge (a b : F) (h : Gap a b) : ScalarPlusRankOne (σ (T a b)) := by
    rcases (gap_cut h).1 with e|⟨e,f⟩
    · have le : a ≤ b := by omega
      have id : T a b = 1 := by
        apply Subtype.ext
        rw [val w le]
        apply Subtype.ext
        rw [Hexagon.loop_val (Fin.le_def.mp le) (Nat.le_of_lt_succ b.isLt),
          show b.val-a.val = 1 by omega,Disk.Intervals.twist_one]
        rfl
      rwa [id,map_one]
    have cen (g : stabilizer w) : Commute (ρ g) (ρ (T a b).val) := by
      apply Commute.map
      apply Commute.symm
      apply Subtype.ext
      rw [Subgroup.coe_mul,Subgroup.coe_mul,swap w a b,val w (show b ≤ a by omega),
        Hexagon.loop_val (by omega) (by omega),f,e,Nat.sub_zero,Disk.full_interval]
      exact (Disk.full_central g.val).eq
    obtain ⟨z,eq⟩ := StrandDescent.Commuting.schur irr _ cen
    rcases subsingleton_or_nontrivial V with sub|non
    · rw [Subsingleton.elim (σ (T a b)) 1]
      exact one
    obtain ⟨v,nv⟩ := exists_ne (0 : V)
    have c := Reflection.quasi_cyclotomic ρ
      (q _ (intervalGenerators_twist w (chord_interval a b)))
    obtain ⟨m,hm,pz⟩ := (c z v nv (by rw [eq]; rfl)).exists_pow_eq_one
    exact ⟨z,m,0,0,hm,pz,by simpa using eq⟩
  refine ⟨fun e => nz (by rw [e,chord_same]),fun h => bad (edge i j h),fun h => bad ?_⟩
  rw [swap]
  exact edge j i h

/-- Every pair of cuts misses at least one endpoint of an exceptional chord.
Either a long chord is exceptional or at least three short ones are.
For a simple motion at least one exceptional chord in its two fans
must be long or centered at one of its bounding cuts. -/
structure ExceptionalSupport : Prop where
  multiple : ∀ x y : Fin (n+1), x < y → ∃ i j, Away x y i ∧ Exceptional ρ i j
  shorts : ∀ x y : Fin (n+1), x < y → ∃ i j, Exceptional ρ i j ∧
    ¬ ShortAt i j x ∧ ¬ ShortAt i j y
  simple : ∀ p r : Fin (n+1), Gap p r →
    Representation.IsIrreducible ((ordered ρ).comp (moving w p r).subtype) →
    ∃ i j, (i = p ∨ i = r) ∧ Exceptional ρ i j ∧ ∀ a, ShortAt i j a → p = a ∨ r = a

theorem exceptionalSupport_of_failure (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g) (hn : 4 ≤ n)
    (bad : ¬ IntegralModel ρ) : ExceptionalSupport ρ := by
  constructor
  · intro x y xy
    by_contra! h
    apply bad
    apply integralModel_one_exception ρ irr q xy
    exact fun i hi j => not_not.mp fun n => h i j hi n
  · intro x y xy
    by_contra! h
    apply bad
    apply integralModel_two_short ρ irr q hn xy
    exact fun i j b => or_iff_not_imp_left.mpr (h i j b)
  intro p r gap simple
  by_contra! h
  apply bad
  apply integralModel_of_moving_character ρ irr q gap simple
  apply moving_character_of_short ρ q hn gap
  intro i j hi b
  exact h i j hi b

theorem exceptional_four {w : Fin 4 → I} {ρ : Representation ℂ (stabilizer w) V}
    (irr : ρ.IsIrreducible) (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (support : ExceptionalSupport ρ) (x y : Fin 5) (xy : x < y) :
    ∃ a : Fin 5, a ≠ x ∧ a ≠ y ∧ ∃ i j, ShortAt i j a ∧ Exceptional ρ i j := by
  obtain ⟨i,j,b,nx,ny⟩ := support.shorts x y xy
  have all : ∀ i j : Fin 5, i ≠ j ∧ ¬ Gap i j ∧ ¬ Gap j i → ∃ a, ShortAt i j a := by
    unfold ShortAt Gap
    decide
  obtain ⟨a,h⟩ := all i j (exceptional_proper ρ irr q b)
  exact ⟨a,fun e => nx (e ▸ h),fun e => ny (e ▸ h),i,j,h,b⟩

end CatLib.Frobenius.External
