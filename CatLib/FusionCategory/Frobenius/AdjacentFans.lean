/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 04:21:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FanWords
public import CatLib.FusionCategory.Frobenius.MotionNormal
public import CatLib.FusionCategory.Frobenius.FourReflections

/-! # Chords from two adjacent cuts -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Motion
open ArtinBraid Sphere ColoredBraid OrderedCover RankOneUpdate Fan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {I : Type*} {n : ℕ} (w : Fin n → I)
local notation "F" => Fin (n+1)

def atCut (p : F) (i : ℕ) : F :=
  if hi : i ≤ n then
    if h : p.val+i ≤ n then ⟨p.val+i,by omega⟩ else ⟨p.val+i-(n+1),by omega⟩
  else p

variable {p q : Fin (n+1)}

theorem gap_cut (h : Gap p q) :
    (p.val + 1 = q.val ∨ p.val = n ∧ q.val = 0) ∧ 1 ≤ n := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · have := b ⟨p.val+1,by omega⟩
    simp only [Fin.le_def] at this
    omega
  have h₁ := b ⟨n,by omega⟩
  have h₂ := b ⟨0,by omega⟩
  simp only [Fin.le_def] at h₁ h₂
  omega

theorem cut_surjective (p x : F) : ∃ i, atCut p i = x := by
  by_cases h : p ≤ x
  · refine ⟨x.val - p.val,Fin.ext ?_⟩
    unfold atCut
    split_ifs <;> (try simp only) <;> omega
  refine ⟨n+1+x.val-p.val,Fin.ext ?_⟩
  unfold atCut
  split_ifs <;> (try simp only) <;> omega

theorem cut_edge (h : Gap p q) {i j : ℕ} (cross : ¬ Apart p (atCut p i) q (atCut p j)) :
    1 < i ∧ i < j ∧ j ≤ n := by
  have e := gap_cut h
  unfold Apart at cross
  simp only [Fin.lt_def,Fin.val_min,Fin.val_max] at cross
  unfold atCut at cross
  split_ifs at cross <;> (try simp only at cross) <;> omega

theorem cut_circle (h : Gap p q) {i k j : ℕ} (hi : 1 < i) (ik : i < k)
    (kj : k < j) (jn : j ≤ n) : Circle p q (atCut p i) (atCut p k) (atCut p j) := by
  have e := gap_cut h
  unfold Circle
  simp only [Fin.lt_def]
  unfold atCut
  split_ifs <;> (try simp only) <;> omega

theorem cut_apart (h : Gap p q) {i j m : ℕ} (hi : 1 < i) (ij : i < j)
    (jm : j ≤ m) (mn : m ≤ n) : Apart q (atCut p m) (atCut p i) (atCut p j) := by
  have e := gap_cut h
  unfold Apart
  simp only [Fin.lt_def,Fin.val_min,Fin.val_max]
  unfold atCut
  split_ifs <;> (try simp only) <;> omega

def fans (p q : F) (x : Label) : Pure w :=
  chord w (if x.1 then q else p) (atCut p x.2)

theorem fans_edge (h : Gap p q) (x y : Label)
    (bad : ¬ Commute (fans w p q x) (fans w p q y)) : Edge n x y := by
  rcases x with ⟨_|_,i⟩ <;> rcases y with ⟨_|_,j⟩
  · exact (bad (separated w (by simp [Apart]; grind))).elim
  · have e := cut_edge h (i := i) (j := j) fun a => bad (separated w a)
    exact ⟨i,j,e.1,e.2.1,e.2.2,.inl ⟨rfl,rfl⟩⟩
  · have e := cut_edge h (i := j) (j := i) fun a => bad (separated w a).symm
    exact ⟨j,i,e.1,e.2.1,e.2.2,.inr ⟨rfl,rfl⟩⟩
  exact (bad (separated w (by simp [Apart]; grind))).elim

variable {w} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Pure w) V)

theorem fans_laws (h : Gap p q) (quasi : ∀ x y, QuasiUnipotent ρ (chord w x y)) :
    Laws ρ n (fans w p q) := by
  refine ⟨fans_edge w h,?_⟩
  intro i k j hi ik kj jn
  obtain ⟨ac,bd,ce,da,eb,rel⟩ := (cyclic w (cut_circle h hi ik kj jn)).rot.rot
  refine ⟨⟨_,_,_,_,_,ac,bd,ce,da,eb,rel⟩,rfl,rfl,rfl,quasi _ _,quasi _ _,?_⟩
  intro m jm mn
  exact ⟨separated w (cut_apart h hi (ik.trans kj) jm mn),
    separated w (by simp [W,Apart]; grind)⟩

def FanReflections (p q : F) : Prop :=
  ∀ t, ScalarPlusRankOne (ρ (chord w p t)) ∧ ScalarPlusRankOne (ρ (chord w q t))

variable [FiniteDimensional ℂ V]

theorem fan_character (h : Gap p q) (quasi : ∀ x y, QuasiUnipotent ρ (chord w x y))
    (two : Tests (Set.range (ρ ∘ fans w p q)) 2) (rank : FanReflections ρ p q) :
    Constituent.IntegralCharacter (ρ.comp (Subgroup.closure (Set.range (fans w p q))).subtype) := by
  apply Constituent.integral_on_closure
  · rintro _ ⟨x,rfl⟩
    exact quasi _ _
  have r : ∀ x, ScalarPlusRankOne (ρ (fans w p q x)) := by
    rintro ⟨_|_,i⟩
    · exact (rank _).1
    exact (rank _).2
  intro l hl
  rw [map_list_prod]
  apply Fan.words (fans_laws ρ h quasi) r two _ _ _ le_rfl
  intro A hA
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hA
  obtain ⟨x,rfl⟩ := hl g hg
  exact ⟨x,rfl⟩

theorem moving_le_fans : moving w p q ≤ Subgroup.closure (Set.range (fans w p q)) := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨x,rfl⟩
  obtain ⟨i,hi⟩ := cut_surjective p x
  rw [step,swap w x p,swap w x q,← hi]
  exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨U i,rfl⟩)
    (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨W i,rfl⟩))

variable (σ : Representation ℂ (stabilizer w) V)

theorem chord_interval (x y : F) : (chord w x y).val ∈ intervalGenerators w :=
  Hexagon.loop_mem (Fin.le_def.mp (show min x y ≤ max x y from min_le_max))
    (Nat.le_of_lt_succ (max x y).isLt)

theorem ordered_fans (h : Gap p q)
    (quasi : ∀ g ∈ twists (stabilizer w), QuasiUnipotent σ g)
    (rank : FanReflections (ordered σ) p q) :
    Constituent.IntegralCharacter ((ordered σ).comp
      (Subgroup.closure (Set.range (fans w p q))).subtype) := by
  refine fan_character _ h ?_ ?_ rank
  · intro x y
    obtain ⟨m,hm,e⟩ := quasi _ (intervalGenerators_twist w (chord_interval x y))
    exact ⟨m,hm,e⟩
  intro l hl len
  apply interval_two σ quasi l _ len
  intro X hx
  obtain ⟨i,rfl⟩ := hl X hx
  exact ⟨_,chord_interval _ _,rfl⟩

theorem moving_character (h : Gap p q)
    (quasi : ∀ g ∈ twists (stabilizer w), QuasiUnipotent σ g)
    (rank : FanReflections (ordered σ) p q) :
    Constituent.IntegralCharacter ((ordered σ).comp (moving w p q).subtype) :=
  fun g => ordered_fans σ h quasi rank ⟨g.val,moving_le_fans g.property⟩

end CatLib.Frobenius.External.Motion
