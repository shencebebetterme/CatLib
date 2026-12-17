/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:07:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrderedChart

/-! # Four-point curves in one ordered chamber

The two moving diagonals cross. The Artin overlap identity supplies
the third triangle-group relation, including when the last packet
does not end at the last strand.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge
open ArtinBraid Sphere Disk Disk.Cuts Disk.Intervals
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {n : ℕ} (r : ℕ)

theorem ordered_period {g : GroupOn n} (ht : TwistProduct g) :
    projection r (endpointPerm n).ker ⟨g,ht.pure⟩ ^ r = 1 := by
  induction ht with
  | disk h => exact projection_period r _ _ h
  | inv h ih =>
    change projection r _ (⟨_,h.pure⟩ : (endpointPerm n).ker)⁻¹ ^ r = 1
    rw [map_inv,inv_pow,ih,inv_one]
  | mul h k c ih jh =>
    let a : (endpointPerm n).ker := ⟨_,h.pure⟩
    let b : (endpointPerm n).ker := ⟨_,k.pure⟩
    have e : Commute a b := Subtype.ext c.eq
    change projection r _ (a*b) ^ r = 1
    rw [map_mul,(e.map _).mul_pow]
    exact (congrArg₂ (· * ·) ih jh).trans (one_mul _)

structure Packets (n : ℕ) where
  cut : Fin 5 → ℕ
  positive : 0 < cut 0
  ordered : StrictMono cut
  bound : cut 4 ≤ n

def Chart.packets (a : Chart n) : Packets n := ⟨a.cut,a.positive,a.ordered,a.bound⟩

namespace Packets
variable (p : Packets n)

theorem le (i : Fin 5) : p.cut i ≤ n :=
  (p.ordered.monotone (Fin.le_last i)).trans p.bound

def loopAt (x : Diagonal) : Ordered r n :=
  projection r _ (between n (p.cut x.1) (p.cut x.2))

theorem periodic (x : Diagonal) (hx : diagonal x) : p.loopAt r x ^ r = 1 := by
  apply projection_period
  have h : p.cut x.1 < p.cut x.2 := p.ordered (Fin.lt_def.mpr (by have := hx.1; omega))
  rw [between_val h (p.le _)]
  exact interval_twist _ _ _ (by have := p.le x.2; omega)

theorem between_overlap {i j k l : ℕ} (ij : i < j) (jk : j < k) (kl : k < l) (hn : l ≤ n) :
    (projection r _ (between n i k) * projection r _ (between n j l))^r = 1 := by
  have t : TwistProduct (between n i k * between n j l).val := by
    rw [Subgroup.coe_mul,between_val (show i < k by omega) (by omega),
      between_val (show j < l by omega) hn]
    have e := overlap (strand_artin n) (TwistProduct.closed n)
      (fun a b hab => .disk (interval_twist _ a b hab))
      i (j-i) (k-j) (l-k) (by omega)
    rwa [show j-i+(k-j) = k-i by omega, show i+(j-i) = j by omega,
      show k-j+(l-k) = l-j by omega] at e
  rw [← map_mul]
  exact ordered_period r t

theorem overlap_period (x y : Diagonal) (h : x.1 < y.1 ∧ y.1 < x.2 ∧ x.2 < y.2) :
    (p.loopAt r x * p.loopAt r y)^r = 1 :=
  between_overlap r (p.ordered h.1) (p.ordered h.2.1) (p.ordered h.2.2) (p.le _)

variable {s x y : Diagonal}

theorem triangle (e : Edge s x y) :
    ∃ f : Ordered r 4 →* Ordered r n,
      f (Four.zero r) = p.loopAt r x ∧ f (Four.one r) = p.loopAt r y := by
  refine (Four.triangle_iff _ _ _).mpr ⟨p.periodic r _ e.start,p.periodic r _ e.finish,?_⟩
  rcases e.alternate with h|h
  · exact p.overlap_period r _ _ h
  · have t := p.overlap_period r _ _ h
    have a := congrArg (MulAut.conj (p.loopAt r x)) t
    rwa [map_pow,map_one,MulAut.conj_apply,← mul_assoc,mul_inv_cancel_right] at a

def edge (e : Edge s x y) := (p.triangle r e).choose

theorem endpoints (e : Edge s x y) :
    p.edge r e (Four.zero r) = p.loopAt r x ∧ p.edge r e (Four.one r) = p.loopAt r y :=
  (p.triangle r e).choose_spec

end Packets
end CatLib.Frobenius.Hodge
