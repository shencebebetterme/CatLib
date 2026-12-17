/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 23:19:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PentagonTwists

/-! # Periods under the braid action

Track both entries and products of neighboring entries. These are
precisely the input periods needed for a change of coordinates.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Pentagon
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {G : Type} [Group G]

variable {r : ℕ}

/-- The ten period conditions on a diagram. -/
structure Bounded (r : ℕ) (p : Diagram G) : Prop where
  a : p.a^r = 1
  b : p.b^r = 1
  c : p.c^r = 1
  d : p.d^r = 1
  e : p.e^r = 1
  ab : (p.a*p.b)^r = 1
  bc : (p.b*p.c)^r = 1
  cd : (p.c*p.d)^r = 1
  de : (p.d*p.e)^r = 1
  ea : (p.e*p.a)^r = 1

namespace Bounded
variable {p : Diagram G}

theorem rot (h : Bounded r p) : Bounded r p.rot :=
  ⟨h.b,h.c,h.d,h.e,h.a,h.bc,h.cd,h.de,h.ea,h.ab⟩

theorem conj (h : Bounded r p) (g : G) : Bounded r (p.conj g) := by
  constructor <;> simp only [Diagram.conj,Diagram.map,← map_mul,← map_pow,
    h.a,h.b,h.c,h.d,h.e,h.ab,h.bc,h.cd,h.de,h.ea,map_one]

private theorem prod {x y : G} (c : Commute x y) (hx : x^r = 1) (hy : y^r = 1) :
    (x*y)^r = 1 := by rw [c.mul_pow,hx,hy,one_mul]

private theorem swap {x y : G} (h : (x*y)^r = 1) : (y*x)^r = 1 := by
  have e : y*x = MulAut.conj y (x*y) := by simp [MulAut.conj_apply,← mul_assoc]
  rw [e,← map_pow,h,map_one]

private theorem rev {x y : G} (h : (x*y)^r = 1) : (y⁻¹*x⁻¹)^r = 1 := by
  rw [← mul_inv_rev,inv_pow,h,inv_one]

private theorem reduce {x y : G} (c : Commute x y) (hy : y^r = 1)
    (h : (x*y⁻¹)^r = 1) : x^r = 1 := by
  rwa [c.inv_right.mul_pow,inv_pow,hy,inv_one,mul_one] at h

theorem turn (h : Bounded r p) : Bounded r p.turn := by
  have x : p.turn.b^r = 1 := by
    change (p.d*p.b⁻¹*p.a⁻¹)^r = 1
    rw [mul_assoc]
    exact prod (p.bd.symm.inv_right.mul_right p.da.inv_right) h.d (rev h.ab)
  have z : p.turn.e^r = 1 := by
    change (p.c*p.e⁻¹*p.a⁻¹)^r = 1
    rw [mul_assoc]
    exact prod (p.ce.inv_right.mul_right p.ac.symm.inv_right) h.c (rev (swap h.ea))
  refine ⟨h.a,x,h.c,h.d,z,swap ?_,?_,h.cd,swap ?_,?_⟩
  · change (p.d*p.b⁻¹*p.a⁻¹*p.a)^r = 1
    rw [inv_mul_cancel_right]
    exact prod p.bd.symm.inv_right h.d (by rw [inv_pow,h.b,inv_one])
  · apply reduce (p.turn.eb.symm.mul_left p.turn.ce) z
    have e : p.turn.b*p.turn.c*p.turn.e⁻¹ = p.b⁻¹*(p.d*p.e) := by
      change p.d*p.b⁻¹*p.a⁻¹*p.c*(p.c*p.e⁻¹*p.a⁻¹)⁻¹ = _
      rw [mul_assoc _ p.a⁻¹,p.ac.inv_left.eq,p.bd.symm.inv_right.eq,p.ce.inv_right.eq]
      group
    rw [e]
    exact prod (p.bd.inv_left.mul_right p.eb.symm.inv_left) (by rw [inv_pow,h.b,inv_one]) h.de
  · apply reduce (p.turn.eb.mul_left p.turn.bd.symm) x
    have e : p.turn.e*p.turn.d*p.turn.b⁻¹ = p.e⁻¹*(p.c*p.b) := by
      change p.c*p.e⁻¹*p.a⁻¹*p.d*(p.d*p.b⁻¹*p.a⁻¹)⁻¹ = _
      rw [mul_assoc _ p.a⁻¹,p.da.symm.inv_left.eq,p.ce.inv_right.eq,p.bd.symm.inv_right.eq]
      group
    rw [e]
    exact prod (p.ce.symm.inv_left.mul_right p.eb.inv_left) (by rw [inv_pow,h.e,inv_one]) (swap h.bc)
  · change (p.c*p.e⁻¹*p.a⁻¹*p.a)^r = 1
    rw [inv_mul_cancel_right]
    exact prod p.ce.inv_right h.c (by rw [inv_pow,h.e,inv_one])

theorem entry_pow (h : Bounded r p) (i l : ℕ) : entry p i l ^ r = 1 := by
  induction i generalizing p with
  | zero =>
    by_cases e : l = 2
    · subst l; exact h.a
    by_cases d : l = 3
    · subst l; exact h.d
    rw [entry,one_pow] <;> assumption
  | succ i ih => exact ih h.rot

end Bounded

open ArtinBraid BraidPadding Disk Disk.Intervals
local notation "α" => A (G := G)
local notation "β" => B (G := G)
local notation "γ" => C (G := G)
local notation "δ" => D (G := G)
local notation "ρ" => R (G := G)

def stable (G : Type) [Group G] (r : ℕ) : Subgroup (Equiv.Perm (Diagram G)) where
  carrier := {f | ∀ p, (Bounded r p ↔ Bounded r (f p)) ∧
    ∀ g, f (p.conj g) = (f p).conj g}
  one_mem' _ := ⟨Iff.rfl,fun _ => rfl⟩
  mul_mem' := by
    intro f k hf hk p
    refine ⟨(hk p).1.trans (hf (k p)).1,fun g => ?_⟩
    rw [Equiv.Perm.mul_apply,(hk p).2,(hf _).2]; rfl
  inv_mem' := by
    intro f hf p
    have cancel (q : Diagram G) : f (f⁻¹ q) = q := f.apply_symm_apply _
    have h := hf (f⁻¹ p)
    rw [cancel] at h
    refine ⟨h.1.symm,fun g => f.injective ?_⟩
    rw [cancel,h.2]

theorem action_stable (r : ℕ) (b : GroupOn 5) : action G b ∈ stable G r := by
  let K := stable G r
  have t : α ∈ K := fun p => ⟨⟨Bounded.turn, fun h => by
    change Bounded r p.turn at h
    have e := h.turn.conj p.a⁻¹
    rwa [p.turn_square,← Diagram.conj_mul,inv_mul_cancel,Diagram.conj_one] at e⟩,
      p.turn_conj⟩
  have u : ρ ∈ K := fun _ => ⟨⟨Bounded.rot,fun h => h.rot.rot.rot.rot⟩,fun _ => rfl⟩
  have s {f : Equiv.Perm (Diagram G)} (h : f ∈ K) : ρ⁻¹ * f * ρ ∈ K :=
    K.mul_mem (K.mul_mem (K.inv_mem u) h) u
  suffices ⊤ ≤ K.comap (action G) from this (show b ∈ ⊤ from trivial)
  rw [← show Subgroup.closure (Set.range (generator 5)) = ⊤ by
    rw [generator,PresentedGroup.closure_range_of],Subgroup.closure_le]
  rintro _ ⟨i,rfl⟩
  change action G (generator 5 i) ∈ K
  rw [action_gen]
  apply K.inv_mem
  fin_cases i
  · exact t
  · exact s t
  · exact s (s t)
  · exact s (s (s t))

theorem action_conj (b : GroupOn 5) (p : Diagram G) (g : G) :
    action G b (p.conj g) = (action G b p).conj g :=
  (action_stable 1 b p).2 g

end CatLib.Frobenius.Pentagon
