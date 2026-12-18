/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:51:29 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Lattice.Packing

/-! # Verified enumeration using an integral sum of squares -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean.Lattice
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency true

structure Row where
  line : Line
  fac : ℕ
  step : ℕ

def Row.Good (r : Row) (n : ℕ) := r.line.Valid ∧ r.step = radix^n ∧
  ∀ i : Index, i.val < n → r.line.coeff i = 0

instance (r : Row) (n : ℕ) : Decidable (r.Good n) := by unfold Row.Good; infer_instance

def triangular : List Row → Prop
  | [] => True
  | r::rs => r.Good rs.length ∧ triangular rs

instance triangularDec : (rs : List Row) → Decidable (triangular rs)
  | [] => isTrue trivial
  | r::rs => @instDecidableAnd _ _ (inferInstanceAs (Decidable (r.Good rs.length))) (triangularDec rs)

def entry : List Row → Index → Index → ℤ
  | [], _, _ => 0
  | r::rs, i, j => r.fac * r.line.coeff i * r.line.coeff j + entry rs i j

def lengthSq : List Row → (Index → ℤ) → ℤ
  | [], _ => 0
  | r::rs, a => r.fac * (r.line.dot a)^2 + lengthSq rs a

theorem length_eq (rows : List Row) (a : Index → ℤ) :
    lengthSq rows a = qform (entry rows) a := by
  induction rows with
  | nil => simp [lengthSq,qform,entry]
  | cons r rs ih =>
    rw [lengthSq,ih]
    simp only [qform,entry,mul_add,sum_add_distrib]
    congr 1
    rw [Line.dot,sq]
    simp only [sum_mul,mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring

def Row.cost (r : Row) (x : ℕ) := r.fac * (r.line.mag x)^2

/-- Work from the last coordinate down. The branch with remaining budget
zero is excluded because the original trace bound is strict. -/
def scan (test : ℕ → Bool) : List Row → ℕ → ℕ → Bool
  | [], x, _ => test x
  | r::rs, x, t =>
    let branch := fun z =>
      let y := x + z*r.step
      let c := r.cost y
      Nat.ble t c || scan test rs y (t-c)
    branch 0 && branch 1 && branch 2 && branch 3 && branch 4

def suffix (d : Index → ℕ) (n : ℕ) (i : Index) := if i.val < n then 0 else d i

theorem pack_step (d : Index → ℕ) {n : ℕ} (hn : n < 24) :
    pack (suffix d n) = pack (suffix d (n+1)) + d ⟨n,hn⟩ * radix^n := by
  have eq (i : Index) : suffix d n i * radix^i.val =
      suffix d (n+1) i * radix^i.val + if (⟨n,hn⟩ : Index) = i then d i * radix^i.val else 0 := by
    by_cases e : i.val = n
    · subst n
      simp [suffix]
    simp only [suffix,show (⟨n,hn⟩ : Index) ≠ i from fun h => e (congrArg Fin.val h.symm),
      ite_false,add_zero,show i.val < n+1 ↔ i.val < n by omega]
  simp only [pack,eq,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]

theorem scan_step (test : ℕ → Bool) (rs : List Row) (r : Row) (x t z : ℕ) (hz : z ≤ 4)
    (searched : scan test (r::rs) x t = true) :
    let y := x + z*r.step
    let c := r.cost y
    Nat.ble t c = true ∨ scan test rs y (t-c) = true := by
  simp only [scan,Bool.and_eq_true] at searched
  rcases searched with ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩
  dsimp only
  rw [← Bool.or_eq_true]
  interval_cases z <;> assumption

theorem scan_sound (test : ℕ → Bool) (rows : List Row) (d : Index → ℕ)
    (hd : ∀ i, d i ≤ 4) (ok : triangular rows) (n : rows.length ≤ 24) (t : ℕ)
    (le : lengthSq rows (fun i => (d i:ℤ)-2) < t)
    (searched : scan test rows (pack (suffix d rows.length)) t = true) :
    test (pack d) = true := by
  induction rows generalizing t with
  | nil =>
    rw [scan,List.length_nil,show suffix d 0 = d by funext i; simp [suffix]] at searched
    exact searched
  | cons r rs ih =>
    change r.Good rs.length ∧ triangular rs at ok

    have hn : rs.length < 24 := n
    let i : Index := ⟨rs.length,hn⟩
    have pass := scan_step test rs r _ _ _ (hd i) searched
    dsimp only [List.length_cons,i] at pass
    rw [ok.1.2.1,← pack_step d hn] at pass
    have weight : (r.cost (pack (suffix d rs.length)):ℤ) =
        r.fac * (r.line.dot (fun j => (d j:ℤ)-2))^2 := by
      have l (j) : suffix d rs.length j ≤ 4 := by unfold suffix; split <;> simp [hd]
      rw [Row.cost,Nat.cast_mul,Nat.cast_pow,r.line.sq_mag ok.1.1 l]
      suffices r.line.dot (fun j => (suffix d rs.length j : ℤ) - 2) =
          r.line.dot (fun j => (d j:ℤ)-2) by rw [this]
      apply sum_congr rfl
      intro j _
      dsimp only [suffix]
      split
      · rename_i h
        simp [ok.1.2.2 j h]
      rfl
    rw [lengthSq,← weight] at le
    have nn : 0 ≤ lengthSq rs (fun i => (d i:ℤ)-2) := by
      clear ih
      generalize (fun i => (d i:ℤ)-2) = a
      suffices ∀ l : List Row, 0 ≤ lengthSq l a from this rs
      intro l
      induction l with
      | nil => exact le_rfl
      | cons _ _ ih => rw [lengthSq]; exact add_nonneg (by positivity) ih

    rcases pass with fail|succ
    · have h := Nat.le_of_ble_eq_true fail
      omega
    exact ih ok.2 (by omega) (t-r.cost (pack (suffix d rs.length))) (by omega) succ

theorem length_scale {s : Bool} {rows : List Row} {scale : ℕ}
    (eq : ∀ i j, entry rows i j = (scale:ℤ) * gram s i j) (a : Index → ℤ) :
    lengthSq rows a = (scale:ℤ) * qform (gram s) a := by
  rw [length_eq]
  simp only [qform,eq,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem pack_zero (d : Index → ℕ) (n : ℕ) (len : n = 24) : pack (suffix d n) = 0 := by
  apply sum_eq_zero
  intro i _
  rw [suffix,ite_eq_left (by rw [len]; exact i.isLt),zero_mul]

theorem certify {s : Bool} {rows : List Row} {scale : ℕ} {test : ℕ → Bool}
    (pos : 0 < scale) (len : rows.length = 24) (good : triangular rows)
    (eq : ∀ i j, entry rows i j = (scale:ℤ) * gram s i j)
    (check : scan test rows 0 (scale*92) = true)
    (a : Index → ℤ) (lt : qform (gram s) a < 92) :
    test (pack (fun i => (a i + 2).toNat)) = true := by
  let d (i) := (a i+2).toNat
  have h (i) := box s a lt i
  have hd (i) : d i ≤ 4 := by
    unfold d
    have m := h i
    clear * - m
    omega
  apply scan_sound test rows d hd good len.le (scale*92)
  · have e : (fun i => (d i:ℤ)-2) = a := by
      funext i
      unfold d
      have m := h i
      clear * - m
      omega
    have b := mul_lt_mul_of_pos_left lt (Nat.cast_pos.mpr pos : (0:ℤ) < scale)
    rw [e,length_scale eq,Nat.cast_mul,Nat.cast_ofNat]
    exact b
  rw [pack_zero d _ len]
  exact check

end CatLib.CyclotomicMean.Lattice
