/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:59:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.StrandProfile

/-! # Factoring the projective pure action through a prefix -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Profile
open Module ArtinBraid BraidPadding Sphere ColoredBraid Disk Disk.Intervals Disk.Mask
  RankOneUpdate OrderedCover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I : Type*} {n k : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem cut_arc {J : Type*} (p : Mask n k) (u : Fin k → J) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    p.cut (arc w i j).val = (arc u (p.count i) (p.count j)).val := by
  unfold arc
  rw [← p.mono.map_min,← p.mono.map_max,Hexagon.loop_val min_le_max (by omega),
    Hexagon.loop_val (p.mono min_le_max) (p.bound _),cut_twist _ _ _ (by omega),
    Nat.add_sub_of_le min_le_max]

def erase (p : Mask n k) (w : Fin n → I) : Pure w →* GroupOn k where
  toFun g := p.cut g.val.val
  map_one' := p.cut_one
  map_mul' a b := (p.cut_mul a.val.val b.val.val).trans
    (by rw [act_pure _ (show endpointPerm n b.val.val = 1 from b.property)])

theorem erase_pure (p : Mask n k) (g : Pure w) : endpointPerm k (erase p w g) = 1 := by
  suffices ⊤ ≤ ((endpointPerm k).comp (erase p w)).ker from this (Subgroup.mem_top g)
  apply Motion.generated
  intro x y _
  change endpointPerm k (p.cut (arc w x y).val) = 1
  rw [cut_arc p (id : Fin k → Fin k) (by omega) (by omega)]
  exact (arc_disk (w := (id : Fin k → Fin k)) (p.bound _) (p.bound _)).pure

variable (h : k ≤ n) (ρ : Representation ℂ (stabilizer w) V)

def shrink (h : k ≤ n) (w : Fin n → I) : Pure w →* stabilizer (colors h w) :=
  (erase (first h) w).codRestrict _ fun g => pure_le_stabilizer _ (erase_pure _ g)

theorem insert_arc {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    sectionMap h w (arc (colors h w) i j) = arc w i j := by
  apply Subtype.ext
  change put h (arc _ i j).val = _
  unfold arc
  rw [Hexagon.loop_val min_le_max (by omega),Hexagon.loop_val min_le_max (by omega),
    put_twist _ _ _ (by omega)]

theorem factor (tail : Tail ρ k) (g : Pure w) :
    projectiveAction ρ g.val = projectiveAction ρ (sectionMap h w (shrink h w g)) := by
  let f := (projectiveAction ρ).comp (Pure w).subtype
  let u := (projectiveAction ρ).comp ((sectionMap h w).comp (shrink h w))
  suffices ⊤ ≤ f.eqLocus u from this (Subgroup.mem_top g)
  apply Motion.generated
  intro x y _
  have e : shrink h w (Motion.chord w x y) = arc (colors h w) (min x.val k) (min y.val k) := by
    apply Subtype.ext
    change (first h).cut (arc w x y).val = _
    rw [cut_arc _ (colors h w) (by omega) (by omega),first_count,first_count]
  change projectiveAction ρ (arc w x y) = projectiveAction ρ
    (sectionMap h w (shrink h w (Motion.chord w x y)))
  rw [e,insert_arc h (by omega) (by omega)]
  exact shorten tail (by omega) (by omega)

theorem agree (tail : Tail ρ k) {a b : stabilizer w} (ha : a ∈ Pure w) (hb : b ∈ Pure w)
    (e : (first h).cut a.val = (first h).cut b.val) :
    projectiveAction ρ a = projectiveAction ρ b := by
  have eq : shrink h w ⟨a,ha⟩ = shrink h w ⟨b,hb⟩ := Subtype.ext e
  exact (factor h ρ tail ⟨a,ha⟩).trans ((congrArg (fun x => projectiveAction ρ
    (sectionMap h w x)) eq).trans (factor h ρ tail ⟨b,hb⟩).symm)

end CatLib.Frobenius.External.Profile
