/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 04:38:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RemoteMotions

/-! # Testing integral traces on two adjacent fans at a time -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Module ArtinBraid Sphere ColoredBraid OrderedCover Constituent Motion RankOneUpdate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I : Type*} {n : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (stabilizer w) V)
local notation "F" => Fin (n+1)

def fanSet (w : Fin n → I) (p q : F) : Set (stabilizer w) :=
  Set.range fun i => (fans w p q i).val

theorem fanSet_sub (p q : F) : fanSet w p q ⊆ intervalGenerators w := by
  rintro _ ⟨i,rfl⟩
  exact chord_interval _ _

def FirstSimple : Prop :=
  ∃ p q : F, p.val = 0 ∧ q.val = p.val+1 ∧
    Representation.IsIrreducible ((ordered ρ).comp (moving w p q).subtype)

theorem moving_character_of_fan (quasi : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    {p q : F} (test : ∀ l : List (stabilizer w), (∀ g ∈ l, g ∈ fanSet w p q) →
      IsIntegral ℤ (LinearMap.trace ℂ V (ρ l.prod))) :
    IntegralCharacter ((ordered ρ).comp (moving w p q).subtype) := by
  have a : IntegralCharacter ((ordered ρ).comp
      (Subgroup.closure (Set.range (fans w p q))).subtype) := by
    apply integral_on_closure
    · rintro _ ⟨i,rfl⟩
      obtain ⟨m,hm,un⟩ := quasi (fans w p q i).val
        (intervalGenerators_twist w (fanSet_sub p q ⟨i,rfl⟩))
      exact ⟨m,hm,un⟩
    intro l hl
    have t := test (l.map (Pure w).subtype) (by
      intro g hg
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg
      obtain ⟨i,rfl⟩ := hl x hx
      exact ⟨i,rfl⟩)
    rw [← map_list_prod] at t
    exact t
  exact fun g => a ⟨g.val,moving_le_fans g.property⟩

def ChosenFan (p : F) : Prop :=
  (p.val = 0 ∧ FirstSimple ρ) ∨ (2 ≤ p.val ∧ ¬ FirstSimple ρ)

def FanSupport (l : List (stabilizer w)) : Prop :=
  ∃ p q : F, q.val = p.val+1 ∧ ChosenFan ρ p ∧ ∀ g ∈ l, g ∈ fanSet w p q

theorem integralModel_of_fan_tests (irr : ρ.IsIrreducible)
    (quasi : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (test : ∀ p q : F, q.val = p.val+1 → ChosenFan ρ p →
      ∀ l : List (stabilizer w), (∀ g ∈ l, g ∈ fanSet w p q) →
        IsIntegral ℤ (LinearMap.trace ℂ V (ρ l.prod))) : IntegralModel ρ := by
  have ic (p q : F) (e : q.val = p.val+1) (h : ChosenFan ρ p) :
      IntegralCharacter ((ordered ρ).comp (moving w p q).subtype) := by
    exact moving_character_of_fan ρ quasi (test p q e h)
  by_cases first : FirstSimple ρ
  · obtain ⟨p,q,z,e,s⟩ := first
    exact integralModel_of_moving_character ρ irr quasi (gap_next e) s
      (ic p q e (.inl ⟨z,p,q,z,e,s⟩))
  by_cases pos : 0 < n
  case neg => exact integralModel_of_motions ρ irr 0 fun p q e _ => by omega
  let y : F := ⟨1,by omega⟩
  have y1 : y.val = 1 := rfl
  have z : (0 : F).val = 0 := rfl
  apply integralModel_of_remote_gap ρ irr quasi (gap_next (x := 0) y1)
  intro p q gap a b
  unfold Away at a b
  have e := (gap_cut gap).1
  exact ic p q (by omega) (.inr ⟨by omega,first⟩)

theorem trace_of_fan_reflections (quasi : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    {p q : F} (gap : Gap p q) (l : List (stabilizer w))
    (gen : ∀ g ∈ l, g ∈ fanSet w p q) (rank : ∀ g ∈ l, ScalarPlusRankOne (ρ g)) :
    IsIntegral ℤ (LinearMap.trace ℂ V (ρ l.prod)) := by
  have laws := fans_laws (ordered ρ) gap (by
    intro x y
    obtain ⟨m,hm,h⟩ := quasi _ (intervalGenerators_twist w (chord_interval x y))
    exact ⟨m,hm,h⟩)
  have two : Tests (Set.range (ordered ρ ∘ fans w p q)) 2 := by
    intro s hs len
    apply interval_two ρ quasi s _ len
    intro A ha
    obtain ⟨i,rfl⟩ := hs _ ha
    exact ⟨_,chord_interval _ _,rfl⟩
  rw [map_list_prod]
  apply Fan.selected_words laws {A | A ∈ l.map ρ} _ two _ _ _ (fun _ h => h) le_rfl
  · rintro A h
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
    exact rank g hg
  intro A h
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,rfl⟩ := gen g hg
  exact ⟨i,rfl⟩

end CatLib.Frobenius.External
