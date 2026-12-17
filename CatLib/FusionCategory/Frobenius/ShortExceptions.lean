/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 05:45:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FanLeaf

/-! # Two arbitrary exceptional short chords -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Module ArtinBraid Sphere ColoredBraid OrderedCover Constituent RankOneUpdate Motion
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {I : Type*} {n : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (stabilizer w) V)
local notation "F" => Fin (n+1)
local notation "T" => chord w
local notation "σ" => ordered ρ

/-- The chord cuts off the two gaps on either side of a specified vertex. -/
def Motion.ShortAt (i j a : F) : Prop :=
  Gap i a ∧ Gap a j ∨ Gap j a ∧ Gap a i

namespace Motion

variable {p r i j a d t b : Fin (n+1)}

private theorem oriented (g : Gap p r) (h : ShortAt i j a) (e : i = p ∨ i = r)
    (miss : p ≠ a ∧ r ≠ a) :
    i = p ∧ Gap j a ∧ Gap a p ∨ i = r ∧ Gap r a ∧ Gap a j := by
  have l := (gap_cut g).1
  rcases h with ⟨u,v⟩|⟨u,v⟩
  · have m := (gap_cut u).1
    have eq : i = r := by omega
    exact .inr ⟨eq,eq ▸ u,v⟩
  have m := (gap_cut v).1
  have eq : i = p := by omega
  exact .inl ⟨eq,u,eq ▸ v⟩

theorem ShortAt.cross (h : ShortAt i j a) (ne : d ≠ a) (cross : ¬ Apart i j d t) : t = a := by
  rcases h with ⟨u,v⟩|⟨u,v⟩
  · exact cross_short u v ne cross
  apply cross_short u v ne
  rwa [Apart,min_comm j i,max_comm j i]

theorem ShortAt.distinct (hn : 4 ≤ n) (g : Gap p r)
    (hi : ShortAt i j a) (ei : i = p ∨ i = r) (ma : p ≠ a ∧ r ≠ a)
    (hd : ShortAt d t b) (ed : d = p ∨ d = r) (mb : p ≠ b ∧ r ≠ b)
    (ne : i = d → j ≠ t) : d ≠ i ∧ t ≠ a := by
  have f := (gap_cut g).1
  rcases oriented g hi ei ma with ⟨c,u,v⟩|⟨c,u,v⟩ <;>
    rcases oriented g hd ed mb with ⟨e,w,z⟩|⟨e,w,z⟩
  all_goals
    have u' := (gap_cut u).1
    have v' := (gap_cut v).1
    have w' := (gap_cut w).1
    have z' := (gap_cut z).1
    by_cases same : i = d
    · have := ne same
      omega
    omega

end Motion

theorem moving_character_of_short (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (hn : 4 ≤ n) {p r : F} (gap : Gap p r)
    (rank : ∀ i j, i = p ∨ i = r → ¬ ScalarPlusRankOne (σ (T i j)) →
      ∃ a, ShortAt i j a ∧ p ≠ a ∧ r ≠ a) :
    IntegralCharacter ((σ).comp (moving w p r).subtype) := by
  apply moving_character_of_leaves ρ q gap
  intro h hh bad
  obtain ⟨i,j,hi,rfl⟩ := fan_chord hh
  obtain ⟨a,ha,ma⟩ := rank i j hi bad
  let z := if i = p then r else p
  refine ⟨(T z a).val,?_,?_⟩
  · intro g hg ng
    obtain ⟨d,t,hd,rfl⟩ := fan_chord hg
    have cross : ¬ Apart i j d t := fun e => ng ((separated w e).map (Pure w).subtype)
    have u := ha.cross (show d ≠ a by grind) cross
    have ne : d ≠ i := by rintro rfl; apply cross; unfold Apart; grind
    have dz : d = z := by unfold z; grind
    rw [dz,u]
  intro g hg bg ne
  obtain ⟨d,t,hd,rfl⟩ := fan_chord hg
  obtain ⟨b,hb,mb⟩ := rank d t hd bg
  obtain ⟨nd,nt⟩ := ha.distinct hn gap hi ma hb hd mb (by rintro rfl rfl; contradiction)
  have dz : d = z := by unfold z; grind
  constructor
  · have h : Apart i j d t := Classical.byContradiction fun e =>
        nt (ha.cross (show d ≠ a by grind) e)
    exact (separated w h).map (Pure w).subtype
  rw [dz]
  exact (separated w (show Apart z a z t by unfold Apart; grind)).map (Pure w).subtype

/-- The two exceptional short chords can be at arbitrary positions in
the cyclic ordering, including at the outside mark. -/
theorem integralModel_two_short (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g) (hn : 4 ≤ n)
    {x y : F} (xy : x < y)
    (rank : ∀ i j, ¬ ScalarPlusRankOne (σ (T i j)) → ShortAt i j x ∨ ShortAt i j y) :
    IntegralModel ρ := by
  apply integralModel_of_remote ρ irr q xy
  · intro u v _ _
    left
    by_contra bad
    rcases rank x y bad with (⟨h,_⟩|⟨_,h⟩)|(⟨_,h⟩|⟨h,_⟩) <;>
      rcases h with ⟨a,_⟩|⟨a,_⟩ <;> exact (lt_irrefl _ a).elim
  intro p r g hp hr
  apply moving_character_of_short ρ q hn g
  intro i j _ bad
  rcases rank i j bad with h|h
  · exact ⟨x,h,hp.1,hr.1⟩
  exact ⟨y,h,hp.2,hr.2⟩

end CatLib.Frobenius.External
