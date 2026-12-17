/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:32:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketMotion
public import CatLib.FusionCategory.Frobenius.OrderedConstituents

/-! # The chord relations on the pure braid group before imposing a level -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Motion
open ArtinBraid BraidPadding Sphere ColoredBraid Disk Disk.Intervals OrderedCover Hexagon
  Chord Pentagon
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {I : Type*} {n : ℕ} (w : Fin n → I)
local notation "F" => Fin (n+1)

def chord (x y : Fin (n+1)) : Pure w :=
  ⟨Hexagon.loop w (min x y).val (max x y).val,
    (show DiskTwist _ from intervalGenerators_twist w
      (loop_mem (Fin.le_def.mp (show min x y ≤ max x y from min_le_max)) (Nat.le_of_lt_succ (max x y).isLt))).pure⟩

local notation "T" => chord w

theorem swap (x y : F) : T x y = T y x := by
  unfold chord
  simp only [min_comm x y,max_comm x y]

theorem val {x y : F} (h : x ≤ y) : (T x y).val = Hexagon.loop w x y := by
  change Hexagon.loop w _ _ = _
  rw [min_eq_left h,max_eq_right h]

theorem generated {H : Subgroup (Pure w)} (h : ∀ x y, x < y → T x y ∈ H) : ⊤ ≤ H := by
  have le : Pure w ≤ H.map (Pure w).subtype := by
    refine (intervalGenerators_kernel w).le.trans ((Subgroup.closure_le _).mpr ?_)
    rintro g ⟨i,l,b,e⟩
    by_cases z : l = 0
    · subst l
      exact ⟨1,H.one_mem,Subtype.ext e⟩
    let x : F := ⟨i,by omega⟩
    let y : F := ⟨i+l,by omega⟩
    have xy : x < y := Fin.lt_def.mpr (show i < i+l by omega)
    refine ⟨T x y,h x y xy,?_⟩
    change (T x y).val = g
    rw [val w xy.le]
    apply Subtype.ext
    rw [loop_val (Fin.le_def.mp xy.le) b]
    change twist (strand n) i (i+l-i) = g.val
    rwa [Nat.add_sub_cancel_left]
  intro g _
  obtain ⟨k,hk,e⟩ := le g.property
  exact (show k = g from Subtype.ext e) ▸ hk

def Apart (i j k l : Fin (n+1)) : Prop :=
  ¬ ((min i j < min k l ∧ min k l < max i j ∧ max i j < max k l) ∨
     (min k l < min i j ∧ min i j < max k l ∧ max k l < max i j))

theorem separated {i j k l : F} (h : Apart i j k l) : Commute (T i j) (T k l) := by
  have aux {x y z t : F} (e : max x y ≤ min z t ∨ (min x y ≤ min z t ∧ max z t ≤ max x y)) :
      Commute (T x y) (T z t) := by
    apply Subtype.ext
    exact (apart (MonoidHom.id (stabilizer w)) (Fin.le_def.mp (show min x y ≤ max x y from min_le_max))
      (Nat.le_of_lt_succ (max x y).isLt) (Fin.le_def.mp (show min z t ≤ max z t from min_le_max))
      (Nat.le_of_lt_succ (max z t).isLt) (by simpa only [← Fin.le_def] using e)).eq
  by_cases e : max i j ≤ min k l ∨ (min i j ≤ min k l ∧ max k l ≤ max i j)
  · exact aux e
  exact (aux (by unfold Apart at h; grind)).symm

theorem sorted {i j k l m : F} (a : i < j) (b : j < k) (c : k < l) (d : l < m) :
    CyclicFive (T i k) (T j l) (T k m) (T i l) (T j m) := by
  have bd : Commute (T j l) (T i l) := separated w (by unfold Apart; grind)
  have ce : Commute (T k m) (T j m) := separated w (by unfold Apart; grind)
  have da : Commute (T i l) (T i k) := separated w (by unfold Apart; grind)
  refine ⟨separated w (by unfold Apart; grind),bd,ce,da,separated w (by unfold Apart; grind),
    Pentagon.Diagram.relation bd ce da ?_⟩
  apply Subtype.ext
  simp only [Subgroup.coe_mul,Subgroup.coe_inv,val w (a.trans b).le,val w (b.trans c).le,
    val w (c.trans d).le,val w ((a.trans b).trans c).le,val w ((b.trans c).trans d).le]
  exact (five (MonoidHom.id (stabilizer w)) (Fin.lt_def.mp a) (Fin.lt_def.mp b)
    (Fin.lt_def.mp c) (Fin.lt_def.mp d) (Nat.le_of_lt_succ m.isLt)).rel.eq

def Circle (i j k l m : Fin (n+1)) : Prop :=
  (i < j ∧ j < k ∧ k < l ∧ l < m) ∨
  (j < k ∧ k < l ∧ l < m ∧ m < i) ∨
  (k < l ∧ l < m ∧ m < i ∧ i < j) ∨
  (l < m ∧ m < i ∧ i < j ∧ j < k) ∨
  (m < i ∧ i < j ∧ j < k ∧ k < l)

theorem cyclic {i j k l m : F} (h : Circle i j k l m) :
    CyclicFive (T i k) (T j l) (T k m) (T i l) (T j m) := by
  have loop {x y z u v : F} (a : x < y) (b : y < z) (c : z < u) (d : u < v) :
      CyclicFive (T x z) (T y u) (T z v) (T u x) (T v y) := by
    rw [swap w u x,swap w v y]
    exact sorted w a b c d
  rw [swap w i l,swap w j m]
  rcases h with ⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩
  · exact loop a b c d
  · exact (loop a b c d).rot.rot.rot.rot
  · exact (loop a b c d).rot.rot.rot
  · exact (loop a b c d).rot.rot
  exact (loop a b c d).rot

end CatLib.Frobenius.External.Motion
