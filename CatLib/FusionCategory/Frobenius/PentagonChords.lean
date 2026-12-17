/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 23:25:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PentagonLift
public import CatLib.FusionCategory.Frobenius.TripleBoundary
public import CatLib.FusionCategory.Frobenius.FiveBoundary

/-! # Centerless images of a moving group on five active cuts

The gaps between successive cuts can contain arbitrarily many strands.
Side intervals are central and disappear in any centerless quotient.
The remaining five diagonals form a bounded diagram.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Hodge Pentagon
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {n r : ℕ} {S : Finset ℕ} {G : Type} [Group G]
variable (u : Fin 5 ≃o S) (f : orderedMoving (n := n) r 1 S →* G)

def atPair (i j : Fin 5) := f (edge n r (u i) (u j))

local notation "X" => atPair u f

variable (ok : S ⊆ Finset.Icc 1 n)
include ok

theorem apart {i j k l : Fin 5} (a : i < j) (b : k < l) (h : j ≤ k ∨ (i ≤ k ∧ l ≤ j)) :
    Commute (X i j) (X k l) :=
  (separate ok (u.strictMono a) (u.strictMono b) (h.imp (fun e => u.monotone e)
    (fun e => ⟨u.monotone e.1,u.monotone e.2⟩))).map f

theorem period {i j : Fin 5} (h : i < j) : X i j ^ r = 1 := by
  rw [atPair,← map_pow]
  suffices edge n r (u i) (u j) ^ r = 1 by rw [this,map_one]
  apply Subtype.ext
  rw [Subgroup.coe_pow,edge_val _ _ (u.strictMono h),reorder_one]
  have ij : (u i).val < (u j).val := u.strictMono h
  have hj := (Finset.mem_Icc.mp (ok (u j).property)).2
  apply projection_period
  rw [between_val ij hj]
  exact Disk.interval_twist _ _ _ (by omega)

theorem crossing {i j k l : Fin 5} (a : i < j) (b : j < k) (c : k < l) :
    (X i k * X j l)^r = 1 := by
  rw [atPair,atPair,← map_mul,← map_pow]
  suffices (edge n r (u i) (u k) * edge n r (u j) (u l)) ^ r = 1 by rw [this,map_one]
  apply Subtype.ext
  rw [Subgroup.coe_pow,Subgroup.coe_mul,edge_val _ _ (u.strictMono (a.trans b)),
    edge_val _ _ (u.strictMono (b.trans c)),reorder_one,reorder_one]
  exact Packets.between_overlap r (i := (u i).val) (j := (u j).val) (k := (u k).val)
    (l := (u l).val) (u.strictMono a) (u.strictMono b) (u.strictMono c)
    (Finset.mem_Icc.mp (ok (u l).property)).2

variable (onto : Function.Surjective f) (center : ∀ z : G, (∀ g, Commute g z) → z = 1)

omit ok in
theorem spans (surj : Function.Surjective f) (K : Subgroup G)
    (h : ∀ i j : Fin 5, i < j → X i j ∈ K) : ⊤ ≤ K := by
  have le : ⊤ ≤ K.comap f := by
    apply generated
    intro a b ab
    obtain ⟨i,rfl⟩ := u.surjective a
    obtain ⟨j,rfl⟩ := u.surjective b
    exact h i j (u.lt_iff_lt.mp ab)
  intro g _
  obtain ⟨x,rfl⟩ := surj g
  exact le (Subgroup.mem_top x)

include onto center
theorem side {i j : Fin 5} (h : i.val+1 = j.val ∨ (i = 0 ∧ j = 4)) : X i j = 1 := by
  apply center
  have ij : i < j := by omega
  have le : ⊤ ≤ Subgroup.centralizer {X i j} := by
    apply spans u f onto
    intro k l kl
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    by_cases e : j ≤ k ∨ (i ≤ k ∧ l ≤ j)
    · exact (apart u f ok ij kl e).symm.eq
    exact (apart u f ok kl ij (by omega)).eq
  intro g
  exact Subgroup.mem_centralizer_singleton_iff.mp (le (Subgroup.mem_top g))

def polygon (ok : S ⊆ Finset.Icc 1 n) (onto : Function.Surjective f)
    (center : ∀ z : G, (∀ g, Commute g z) → z = 1) : Diagram G where
  a := X 0 2
  b := X 1 3
  c := X 2 4
  d := X 0 3
  e := X 1 4
  ac := apart u f ok (by decide) (by decide) (by decide)
  bd := (apart u f ok (by decide) (by decide) (by decide)).symm
  ce := (apart u f ok (by decide) (by decide) (by decide)).symm
  da := apart u f ok (by decide) (by decide) (by decide)
  eb := apart u f ok (by decide) (by decide) (by decide)
  rel := by
    apply Diagram.relation
    · exact (apart u f ok (by decide) (by decide) (by decide)).symm
    · exact (apart u f ok (by decide) (by decide) (by decide)).symm
    · exact apart u f ok (by decide) (by decide) (by decide)
    have h := (five ok (u.strictMono (show (0 : Fin 5) < 1 by decide))
      (u.strictMono (show (1 : Fin 5) < 2 by decide))
      (u.strictMono (show (2 : Fin 5) < 3 by decide))
      (u.strictMono (show (3 : Fin 5) < 4 by decide))).map f
    simp only [map_mul,map_inv] at h
    have s := side u f ok onto center (i := 1) (j := 2) (by decide)
    have t := side u f ok onto center (i := 2) (j := 3) (by decide)
    unfold atPair at s t
    rw [s,t,inv_one,mul_one,mul_one] at h
    exact h

theorem bounded : Bounded r (polygon u f ok onto center) := by
  have swap {x y : G} (h : (x*y)^r = 1) : (y*x)^r = 1 := by
    have e : y*x = MulAut.conj y (x*y) := by simp [MulAut.conj_apply,← mul_assoc]
    rw [e,← map_pow,h,map_one]
  constructor
  · exact period u f ok (i := 0) (j := 2) (by decide)
  · exact period u f ok (i := 1) (j := 3) (by decide)
  · exact period u f ok (i := 2) (j := 4) (by decide)
  · exact period u f ok (i := 0) (j := 3) (by decide)
  · exact period u f ok (i := 1) (j := 4) (by decide)
  · exact crossing u f ok (i := 0) (j := 1) (k := 2) (l := 3) (by decide) (by decide) (by decide)
  · exact crossing u f ok (i := 1) (j := 2) (k := 3) (l := 4) (by decide) (by decide) (by decide)
  · exact swap (crossing u f ok (i := 0) (j := 2) (k := 3) (l := 4) (by decide) (by decide) (by decide))
  · exact crossing u f ok (i := 0) (j := 1) (k := 3) (l := 4) (by decide) (by decide) (by decide)
  · exact swap (crossing u f ok (i := 0) (j := 1) (k := 2) (l := 4) (by decide) (by decide) (by decide))

theorem diagonal_spans (K : Subgroup G)
    (h : ∀ i j, Hodge.diagonal (i,j) → X i j ∈ K) : ⊤ ≤ K := by
  apply spans u f onto
  intro i j ij
  by_cases d : Hodge.diagonal (i,j)
  · exact h i j d
  simp only [Hodge.diagonal] at d
  rw [side u f ok onto center (by omega)]
  exact K.one_mem

omit ok onto center in
theorem enumerate {i j : Fin 5} (h : Hodge.diagonal (i,j)) :
    (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨
    (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 4) := by
  simp only [Hodge.diagonal] at h
  omega

theorem polygon_free : Free (polygon u f ok onto center).rot.rot.rot.rot := by
  let p := (polygon u f ok onto center).rot.rot.rot.rot
  intro z hz
  have mem (x : G) (h : z*x*z⁻¹ = x) : x ∈ Subgroup.centralizer {z} :=
    Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp h).symm
  have le : ⊤ ≤ Subgroup.centralizer {z} := by
    apply diagonal_spans u f ok onto center
    intro i j h
    rcases enumerate h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact mem p.b (congrArg Diagram.b hz)
    · exact mem p.c (congrArg Diagram.c hz)
    · exact mem p.d (congrArg Diagram.d hz)
    · exact mem p.e (congrArg Diagram.e hz)
    · exact mem p.a (congrArg Diagram.a hz)
  exact center z (fun g => Subgroup.mem_centralizer_singleton_iff.mp (le (Subgroup.mem_top g)))

/-- Replace the gaps by single marks, keeping the given image of each diagonal. -/
theorem contract : ∃ q : Ordered r 5 →* G, Function.Surjective q ∧
    ∀ d : Diagonal, Hodge.diagonal d → q (Five.chart.loopAt r d) = X d.1 d.2 := by
  let p := (polygon u f ok onto center).rot.rot.rot.rot
  have free : Free p := polygon_free u f ok onto center
  have h : Bounded r p := (bounded u f ok onto center).rot.rot.rot.rot
  let q := realize free h
  have eq : ∀ d : Diagonal, Hodge.diagonal d → q (Five.chart.loopAt r d) = X d.1 d.2 := by
    rintro ⟨i,j⟩ d
    have ij : i.val + 1 < j.val + 1 := by have := d.1; simp only at this; omega
    change realize free h (projection r _ (between 5 (i.val+1) (j.val+1))) = X i j
    rw [realize_between _ _ _ _ ij (by omega)]
    rcases enumerate d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  refine ⟨q,?_,eq⟩
  have le : ⊤ ≤ q.range := diagonal_spans u f ok onto center _ fun i j d =>
    ⟨_,eq (i,j) d⟩
  exact fun g => le (Subgroup.mem_top g)

end CatLib.Frobenius.External.Chord
