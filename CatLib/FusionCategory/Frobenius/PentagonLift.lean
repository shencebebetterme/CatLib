/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 23:21:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PentagonPeriod
public import CatLib.FusionCategory.Frobenius.TriangleAction
public import CatLib.FusionCategory.Frobenius.CutGroup

/-! # From a diagram to an ordered five-point group homomorphism

A pure braid changes the entire diagram by conjugation. If the five
entries have trivial common centralizer the conjugating element is
unique. The ten period equations suffice to factor this homomorphism
through the sphere quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Pentagon
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {G : Type} [Group G]

open ArtinBraid BraidPadding Disk Disk.Intervals Sphere

variable {p : Diagram G} {x y : G} {a b : GroupOn 5} {r : ℕ}

def Moves (p : Diagram G) (a : GroupOn 5) (x : G) :=
  action G a⁻¹ p = p.conj x

theorem Moves.mul (h : Moves p a x) (k : Moves p b y) : Moves p (a*b) (x*y) := by
  unfold Moves at *
  rw [mul_inv_rev,map_mul,Equiv.Perm.mul_apply,h,action_conj,k,Diagram.conj_mul]

theorem Moves.one : Moves p 1 1 := by
  rw [Moves,inv_one,map_one,Diagram.conj_one]; rfl

theorem Moves.inv (h : Moves p a x) : Moves p a⁻¹ x⁻¹ := by
  unfold Moves at *
  apply (action G a⁻¹).injective
  rw [← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one,action_conj,h,
    ← Diagram.conj_mul,inv_mul_cancel,Diagram.conj_one]
  rfl

theorem Moves.pow (h : Moves p a x) (n : ℕ) : Moves p (a^n) (x^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact Moves.one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem Moves.change (h : Moves (action G a⁻¹ p) b x) : Moves p (a*b*a⁻¹) x := by
  unfold Moves at *
  rw [mul_inv_rev,mul_inv_rev,inv_inv,map_mul,map_mul,Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply,h,action_conj,← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one]
  rfl

theorem interval_moves (p : Diagram G) (i l : ℕ) (hi : i+l ≤ 5) :
    Moves p (twist (strand 5) i l) (entry p i l) := by
  rw [Moves,map_inv]
  exact pos_apply p i l hi

theorem disk_moves (hp : Bounded r p) (hb : DiskTwist b) : Moves p (b^r) 1 := by
  obtain ⟨m,a,hm,rfl⟩ := External.disk_collision hb
  have h : Bounded r (action G a⁻¹ p) := (action_stable r a⁻¹ p).1.mp hp
  have e := (Moves.change (a := a) (p := p)
    (interval_moves _ (5-m) m (by omega))).pow r
  rwa [h.entry_pow] at e

theorem outer_moves (p : Diagram G) (hb : OuterTwist b) : Moves p b 1 := by
  have h : action G b = 1 := by
    apply Four.Triangle.outer_criterion hb
    · rw [← full_interval,← inv_eq_one]
      exact five
    · change action G (addStrand 4 (fullTwist 4)) = 1
      rw [← full_interval,External.addStrand_interval _ _ (by decide),← inv_eq_one]
      exact four_last
  rw [Moves,map_inv,h,inv_one,Diagram.conj_one]; rfl

theorem pure_moves (p : Diagram G) (a : (endpointPerm 5).ker) : ∃ x, Moves p a.val x := by
  let K : Subgroup (GroupOn 5) := {
    carrier := {g | ∃ x, Moves p g x}
    one_mem' := ⟨1,Moves.one⟩
    mul_mem' := by rintro _ _ ⟨x,h⟩ ⟨y,k⟩; exact ⟨x*y,h.mul k⟩
    inv_mem' := by rintro _ ⟨x,h⟩; exact ⟨x⁻¹,h.inv⟩ }
  suffices (endpointPerm 5).ker ≤ K from this a.property
  rw [pure_intervals,intervals,Subgroup.closure_le]
  rintro g (h|⟨i,l,_,hl,rfl⟩)
  · exact False.elim h
  · exact ⟨_,interval_moves p i l hl⟩

def Free (p : Diagram G) := ∀ x, p.conj x = p → x = 1

theorem Free.unique (f : Free p) (h : Moves p a x) (k : Moves p a y) : x = y := by
  apply inv_mul_eq_one.mp
  apply f
  rw [Diagram.conj_mul,← show _ = p.conj y from k,show _ = p.conj x from h,
    ← Diagram.conj_mul,inv_mul_cancel,Diagram.conj_one]

def pureMap (f : Free p) : (endpointPerm 5).ker →* G where
  toFun a := (pure_moves p a).choose
  map_one' := f.unique (pure_moves p 1).choose_spec Moves.one
  map_mul' a b := f.unique (pure_moves p (a*b)).choose_spec
    ((pure_moves p a).choose_spec.mul (pure_moves p b).choose_spec)

def realize (f : Free p) (h : Bounded r p) : Ordered r 5 →* G :=
  QuotientGroup.lift _ (pureMap f) (lift_condition r _ _
    (fun a ha => f.unique (pure_moves p (a^r)).choose_spec (disk_moves h ha))
    (fun a ha => f.unique (pure_moves p a).choose_spec (outer_moves p ha)))

theorem realize_between (f : Free p) (h : Bounded r p) (i j : ℕ) (hi : i < j) (hj : j ≤ 5) :
    realize f h (projection r _ (Cuts.between 5 i j)) = entry p i (j-i) := by
  apply f.unique (pure_moves p (Cuts.between 5 i j)).choose_spec
  rw [Cuts.between_val hi hj]
  exact interval_moves p _ _ (by omega)

end CatLib.Frobenius.Pentagon
