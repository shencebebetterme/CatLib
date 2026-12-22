/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 04:49:34 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Eight.Rows

/-! # The only table passing both coefficient tests -/

@[expose] public section
namespace CatLib.IsNearIntegralAt.Eight
set_option maxHeartbeats 1500000

structure Label where
  e : Entry
  y : ℤ
  deriving DecidableEq, Repr

def profiles : List Entry → List (List Label)
  | [] => [[]]
  | e::L =>
    (List.range (e.d.toNat/2+1)).flatMap fun (i : ℕ) =>
      (profiles L).map (Label.mk e i :: ·)

theorem profiles_complete (L : List Label) (h : ∀ l ∈ L, 0 ≤ l.y ∧ 2*l.y ≤ l.e.d) :
    L ∈ profiles (L.map Label.e) := by
  induction L with
  | nil => simp [profiles]
  | cons i L ih =>
    have b := h i (by simp)
    rw [List.map_cons,profiles]
    refine List.mem_flatMap.mpr ⟨i.y.toNat,List.mem_range.mpr (by omega),?_⟩
    rw [Int.toNat_of_nonneg b.1]
    exact List.mem_map.mpr ⟨L,ih fun j hj => h j (by simp [hj]),rfl⟩

def Label.dy (l : Label) := l.e.d * l.y
def Label.py (l : Label) := l.e.p * l.y
def Label.qy (l : Label) := l.e.q * l.y

def Label.equation (a : Sizes) (m r : ℤ) (l : Label) : Prop :=
  2 * a.t * a.total * l.y =
    2 * a.t * (a.t * l.e.d + a.b * m * l.e.p + a.c * r * l.e.q) +
      (a.t + a.b * m + a.c * r) * l.e.res a

instance (a : Sizes) (m r : ℤ) (l : Label) : Decidable (l.equation a m r) := by
  unfold Label.equation
  infer_instance

def accepts (a : Sizes) (L : List Label) : Bool :=
  decide (weight Label.dy L = a.t) &&
    L.all (fun l => decide (l.equation a (weight Label.py L) (weight Label.qy L)))

def survivors : List (Sizes × List Entry) :=
  tables.filter fun (a,L) => (profiles L).any (accepts a)

theorem survives (a : Sizes) (L : List Label)
    (table : (a,L.map Label.e) ∈ tables)
    (bound : ∀ l ∈ L, 0 ≤ l.y ∧ 2*l.y ≤ l.e.d)
    (mass : weight Label.dy L = a.t)
    (valid : ∀ l ∈ L, l.equation a (weight Label.py L) (weight Label.qy L)) :
    (a,L.map Label.e) ∈ survivors := by
  refine List.mem_filter.mpr ⟨table,List.any_eq_true.mpr ⟨L,profiles_complete _ bound,?_⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true mass,List.all_eq_true.mpr
    (fun l hl => decide_eq_true (valid _ hl))⟩

def last : Sizes × List Entry :=
  (⟨36,12,9,2⟩,[⟨1,1,1⟩,⟨1,1,1⟩,⟨2,0,-1⟩,⟨2,0,-1⟩,⟨3,-1,3⟩,⟨4,0,-2⟩])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 24000000 in
theorem enumeration : survivors = [last] := by decide +kernel

end CatLib.IsNearIntegralAt.Eight
