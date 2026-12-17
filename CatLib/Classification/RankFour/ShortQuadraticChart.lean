/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:48:11 +08:00
-/
module

public import Mathlib.Tactic

/-! # The short quadratic character pairs in rank four

The arithmetic chart in §7.3 applies to both signs of the Frobenius
table. Each row lists its radicand, its two numerator vectors, and the
product of the corresponding formal codegrees. The certification is an
integer calculation checked by the Lean kernel.
-/

@[expose] public section
namespace CatLib.RankFour.ShortQuadratic

structure Triple where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

def Triple.dot (a b : Triple) : ℤ := a.x*b.x+a.y*b.y+a.z*b.z

structure Row where
  d : ℕ
  t : Triple
  s : Triple
  product : ℤ
  deriving DecidableEq

/-- The fourteen rows of the published chart. -/
def rows : List Row := [
  ⟨5,⟨2,-1,-1⟩,⟨0,1,1⟩,20⟩, ⟨5,⟨2,-1,1⟩,⟨0,1,1⟩,25⟩,
  ⟨5,⟨-3,-1,-1⟩,⟨1,1,1⟩,25⟩, ⟨2,⟨2,-2,-2⟩,⟨0,2,2⟩,32⟩,
  ⟨3,⟨0,-4,-2⟩,⟨0,2,2⟩,36⟩, ⟨5,⟨-3,-1,1⟩,⟨1,1,1⟩,45⟩,
  ⟨5,⟨-3,-1,-4⟩,⟨1,1,2⟩,45⟩, ⟨13,⟨2,-3,-3⟩,⟨0,1,1⟩,52⟩,
  ⟨2,⟨2,-2,2⟩,⟨0,2,2⟩,64⟩, ⟨2,⟨-2,-2,-6⟩,⟨2,2,4⟩,64⟩,
  ⟨2,⟨-4,-2,0⟩,⟨2,2,2⟩,72⟩, ⟨5,⟨2,-4,-4⟩,⟨0,2,2⟩,80⟩,
  ⟨3,⟨2,-4,0⟩,⟨0,2,2⟩,96⟩, ⟨3,⟨-4,-4,-6⟩,⟨2,2,4⟩,96⟩]

/-- The coordinated sign changes make the radical numerators nonnegative
and permit a nonnegative rational numerator when the radical vanishes. -/
def labels (t s : Triple) (conjugate : Bool) : List (ℤ × ℤ) :=
  let signed (x y : ℤ) := (y,if conjugate && y ≠ 0 then -x else x)
  [signed t.x s.x,signed t.y s.y,signed t.z s.z]

def equivalent (r v : Row) : Prop := r.d = v.d ∧ r.product = v.product ∧
  ((labels v.t v.s false).Perm (labels r.t r.s false) ∨
   (labels v.t v.s true).Perm (labels r.t r.s false))

instance (r v : Row) : Decidable (equivalent r v) := by unfold equivalent; infer_instance

private def support (d : ℕ) (s : Triple) : Prop :=
  2 ≤ d ∧ d%4 ≠ 0 ∧ d%9 ≠ 0 ∧ d%25 ≠ 0 ∧ d%49 ≠ 0 ∧
  0 ≤ s.x ∧ s.x ≤ s.y ∧ 0 < s.y ∧ s.y ≤ s.z ∧ (d:ℤ)*s.dot s < 100 ∧
  (d%4 = 1 ∨ s.x%2=0 ∧ s.y%2=0 ∧ s.z%2=0)

private instance (d : ℕ) (s : Triple) : Decidable (support d s) := by unfold support; infer_instance

/-- Four times the product obtained from G=(dJ+C√d)/2 and its conjugate. -/
def fourProduct (d : ℕ) (s t : Triple) : ℤ := ((d:ℤ)*(s.dot s))^2 - d*(s.dot t)^2

private def allowed (d : ℕ) (s t : Triple) (L : ℤ) : Prop :=
  t.dot t = d*s.dot s-4 ∧ t.x%2=s.x%2 ∧ t.y%2=s.y%2 ∧ t.z%2=s.z%2 ∧
  (s.x=0 → 0 ≤ t.x) ∧ 4*L=fourProduct d s t ∧ (d:ℤ)*s.dot s < L ∧ L < 100 ∧ L ∣ ((d:ℤ)*s.dot s)^2

private instance (d : ℕ) (s t : Triple) (L : ℤ) : Decidable (allowed d s t L) := by unfold allowed; infer_instance

private def signedRange : List ℤ := (List.range 19).map (fun (a : ℕ) => (a:ℤ)-9)
private def unsignedRange : List ℤ := (List.range 8).map (fun (a : ℕ) => (a:ℤ))

private def vectors (l : List ℤ) : List Triple :=
  l.flatMap (fun x => l.flatMap (fun y => l.map (fun z => ⟨x,y,z⟩)))

private def test (d : ℕ) (s t : Triple) : Bool :=
  let L := fourProduct d s t/4
  if allowed d s t L then rows.any (fun r => decide (equivalent r ⟨d,t,s,L⟩)) else true

private def check : Bool := (List.range 50).all fun d =>
  (vectors unsignedRange).all fun s =>
    if support d s then (vectors signedRange).all (test d s) else true

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem certificate : check = true := by decide +kernel

private theorem mem_vectors (l : List ℤ) (s : Triple)
    (x : s.x ∈ l) (y : s.y ∈ l) (z : s.z ∈ l) : s ∈ vectors l :=
  List.mem_flatMap.mpr ⟨_,x,List.mem_flatMap.mpr ⟨_,y,List.mem_map.mpr ⟨_,z,rfl⟩⟩⟩

/-- Every normalized pair satisfying the quadratic orthogonality,
integral-basis parity, support, reciprocal and d-number constraints is
one of the fourteen rows up to conjugation and coordinate permutation. -/
theorem short_pair_mem_chart (d : ℕ) (s t : Triple) (L : ℤ) (squarefree : Squarefree d)
    (rad : 2 ≤ d) (order : 0 ≤ s.x ∧ s.x ≤ s.y ∧ 0 < s.y ∧ s.y ≤ s.z)
    (parity : d%4 = 1 ∨ s.x%2=0 ∧ s.y%2=0 ∧ s.z%2=0)
    (traceParity : t.x%2=s.x%2 ∧ t.y%2=s.y%2 ∧ t.z%2=s.z%2) (zero : s.x=0 → 0 ≤ t.x)
    (orthogonal : t.dot t = d*s.dot s-4) (product : 4*L = fourProduct d s t)
    (reciprocal : (d:ℤ)*s.dot s < L) (short : L < 100) (divides : L ∣ ((d:ℤ)*s.dot s)^2) :
    ∃ r ∈ rows, equivalent r ⟨d,t,s,L⟩ := by
  have dpos : (2:ℤ) ≤ d := by exact_mod_cast rad
  have J : 2 ≤ s.dot s := by
    unfold Triple.dot
    nlinarith only [sq_nonneg s.x,sq_nonneg (s.y-1),sq_nonneg (s.z-1),
      show 1 ≤ s.y by omega,show 1 ≤ s.z by omega]
  have cap : (d:ℤ)*s.dot s < 100 := reciprocal.trans short
  have dr : d < 50 := by
    have h := mul_le_mul_of_nonneg_left J (show (0:ℤ) ≤ d by omega)
    omega
  have js : s.dot s < 50 := by
    have h := mul_le_mul_of_nonneg_right dpos (show 0 ≤ s.dot s by omega)
    omega
  have sr : s.z < 8 := by
    unfold Triple.dot at js
    by_contra! no
    nlinarith only [js,sq_nonneg s.x,sq_nonneg s.y,sq_nonneg (s.z-8),no]
  have im (n : ℕ) (hn : 1 < n) : d%(n*n) ≠ 0 := by
    intro m
    have hu := squarefree n (Nat.dvd_of_mod_eq_zero m)
    exact hn.ne (Nat.isUnit_iff.mp hu).symm
  have sup : support d s := ⟨rad,im 2 (by decide),im 3 (by decide),im 5 (by decide),
    im 7 (by decide),order.1,order.2.1,order.2.2.1,order.2.2.2,cap,parity⟩
  have unsigned (x : ℤ) (lo : 0 ≤ x) (hi : x < 8) : x ∈ unsignedRange :=
    List.mem_map.mpr ⟨x.toNat,List.mem_range.mpr (by omega),by omega⟩
  have sv := mem_vectors _ s (unsigned _ (by omega) (by omega)) (unsigned _ (by omega) (by omega))
    (unsigned _ (by omega) sr)
  have tx : t.dot t < 96 := by omega
  have bound (a : ℤ) (h : a^2 ≤ t.dot t) : -9 ≤ a ∧ a ≤ 9 := by
    constructor <;> by_contra! no <;> first
      | nlinarith only [tx,h,sq_nonneg (a+10),show a ≤ -10 by omega]
      | nlinarith only [tx,h,sq_nonneg (a-10),show 10 ≤ a by omega]
  have signed (a : ℤ) (h : a^2 ≤ t.dot t) : a ∈ signedRange := by
    have b := bound a h
    exact List.mem_map.mpr ⟨(a+9).toNat,List.mem_range.mpr (by omega),by omega⟩
  have tv := mem_vectors _ t
    (signed _ (by unfold Triple.dot; nlinarith only [sq_nonneg t.y,sq_nonneg t.z]))
    (signed _ (by unfold Triple.dot; nlinarith only [sq_nonneg t.x,sq_nonneg t.z]))
    (signed _ (by unfold Triple.dot; nlinarith only [sq_nonneg t.x,sq_nonneg t.y]))
  have cert := List.all_eq_true.mp certificate d (List.mem_range.mpr dr)
  have c := List.all_eq_true.mp cert s sv
  rw [ite_eq_left sup] at c
  have v := List.all_eq_true.mp c t tv
  have hL : fourProduct d s t / 4 = L := by omega
  have admissible : allowed d s t L := ⟨orthogonal,traceParity.1,traceParity.2.1,traceParity.2.2,
    zero,product,reciprocal,short,divides⟩
  unfold test at v
  rw [hL,ite_eq_left admissible] at v
  simpa only [List.any_eq_true,decide_eq_true_eq] using v

end CatLib.RankFour.ShortQuadratic
