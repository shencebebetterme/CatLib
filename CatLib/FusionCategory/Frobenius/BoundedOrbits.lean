/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:37:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RingSymmetries
public import CatLib.FusionCategory.Frobenius.TameValues

/-! # Vertical inertia tested on elements bounded on an orbit -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

open IsLocalRing
variable {G N : Type} [Group G] [Field N] {ρ : G →* RingAut N}
    {W : ValuationSubring N} {x y : N} {p : ℕ}

variable (ρ W) in
def bounded : Subring N := ⨅ g, W.toSubring.comap (ρ g).toRingHom

theorem bounded_iff : x ∈ bounded ρ W ↔ ∀ g, ρ g x ∈ W := Subring.mem_iInf

theorem bounded_le : bounded ρ W ≤ W.toSubring := by
  intro x hx
  change x ∈ W
  simpa only [map_one,RingAut.one_apply] using bounded_iff.mp hx 1

theorem bounded_stable : Stable ρ (bounded ρ W) := by
  intro g x h
  exact bounded_iff.mpr fun a => by
    rw [← RingAut.mul_apply,← map_mul]
    exact bounded_iff.mp h (a*g)

/-- A set of constants representing infinitely many different residues. -/
def ManyUnits (ρ : G →* RingAut N) (W : ValuationSubring N) : Prop :=
  ∃ (T : Set N), T.Infinite ∧ T ⊆ invariants ρ ∧ (∀ a ∈ T, W.valuation a = 1) ∧
    ∀ a ∈ T, ∀ b ∈ T, a ≠ b → W.valuation (a-b) = 1

theorem ManyUnits.shift [Finite G] (u : ManyUnits ρ W) (x : N) :
    ∃ c ∈ invariants ρ, W.valuation c = 1 ∧ ∀ g, 1 ≤ W.valuation (ρ g x + c) := by
  obtain ⟨T,t,h,b,d⟩ := u
  let S (g : G) := {a ∈ T | W.valuation (ρ g x + a) < 1}
  have fin (g) : (S g).Finite := Set.Subsingleton.finite (by
    rintro a ⟨ha,ma⟩ c ⟨hc,mc⟩
    by_contra ne
    have e := W.valuation.map_add (ρ g x + a) (-(ρ g x + c))
    rw [← sub_eq_add_neg,add_sub_add_left_eq_sub,d _ ha _ hc ne,Valuation.map_neg] at e
    exact (max_lt ma mc).not_ge e)
  obtain ⟨c,hc,l⟩ := t.exists_notMem_finite (finite_iUnion fin)
  exact ⟨c,h hc,b c hc,fun g => le_of_not_gt fun m => l (mem_iUnion.mpr ⟨g,hc,m⟩)⟩

theorem shifted (m : 1 ≤ W.valuation (x+y)) (t : W.valuation y = 1) :
    W.valuation (x / (x+y)) ≤ 1 := by
  rw [map_div₀,div_le_iff₀ (lt_of_lt_of_le zero_lt_one m),one_mul]
  have e := W.valuation.map_add (x+y) (-y)
  rwa [add_neg_cancel_right,Valuation.map_neg,t,max_eq_left m] at e

theorem ManyUnits.full [Finite G] (u : ManyUnits ρ W) {a : G}
    (h : ∀ z ∈ bounded ρ W, W.valuation (ρ a z - z) < 1)
    (hx : x ∈ W) : W.valuation (ρ a x - x) < 1 := by
  obtain ⟨c,hc,vc,r⟩ := u.shift x
  have r0 : W.valuation (x+c) = 1 := le_antisymm
    ((W.valuation.map_add _ _).trans (max_le ((W.valuation_le_one_iff _).mpr hx) vc.le))
    (by simpa using r 1)
  have hz : x / (x+c) ∈ bounded ρ W := bounded_iff.mpr fun g => by
    rw [map_div₀,map_add,hc g]
    exact (W.valuation_le_one_iff _).mp (shifted (r g) vc)
  have h1 := h _ hz
  rw [map_div₀,map_add,hc a] at h1
  have neq : x+c ≠ 0 := W.valuation.pos_iff.mp (r0 ▸ zero_lt_one)
  have neq' : ρ a x + c ≠ 0 := W.valuation.pos_iff.mp (lt_of_lt_of_le zero_lt_one (r a))
  have eq : ρ a x / (ρ a x + c) - x / (x + c) =
      (ρ a x - x)*c / ((ρ a x+c)*(x+c)) := by
    rw [div_sub_div _ _ neq' neq]
    congr 1
    ring
  rw [eq,map_div₀,map_mul,map_mul,vc,r0,mul_one,mul_one,div_lt_iff₀
    (lt_of_lt_of_le zero_lt_one (r a)),one_mul] at h1
  suffices W.valuation (ρ a x+c) ≤ 1 from h1.trans_le this
  by_contra! big
  have e := W.valuation.map_add (ρ a x - x) (x+c)
  rw [← add_assoc,sub_add_cancel,r0] at e
  exact (max_lt h1 big).not_ge e

def Scales (ρ : G →* RingAut N) (W : ValuationSubring N) : Prop :=
  ∀ x : N, ∃ c ∈ invariants ρ, W.valuation x = W.valuation c

variable {a : G}

theorem Scales.strict [Finite G] (s : Scales ρ W) (u : ManyUnits ρ W)
    (h : ∀ z ∈ bounded ρ W, W.valuation (ρ a z - z) < 1)
    (hx : x ≠ 0) : W.valuation (ρ a x - x) < W.valuation x := by
  obtain ⟨c,m,e⟩ := s x
  have nc : W.valuation c ≠ 0 := e ▸ (W.valuation.ne_zero_iff.mpr hx)
  have b : x / c ∈ W := (W.valuation_le_one_iff _).mp (by rw [map_div₀,e,div_self nc])
  have t := u.full h b
  rwa [map_div₀,m a,← sub_div,map_div₀,div_lt_iff₀ (lt_of_le_of_ne zero_le (Ne.symm nc)),
    one_mul,← e] at t

theorem finite_strict (h : ∀ z : N, z ≠ 0 → W.valuation (ρ a z - z) < W.valuation z)
    (x : N) (n : ℕ) (hx : x ≠ 0) : W.valuation (ρ (a^n) x - x) < W.valuation x := by
  induction n with
  | zero => simpa using W.valuation.pos_iff.mpr hx
  | succ n ih =>
    have c : W.valuation (ρ (a^n) x) ≤ W.valuation x := by
      have v := W.valuation.map_add (ρ (a^n) x - x) x
      rwa [sub_add_cancel,max_eq_right ih.le] at v
    rw [pow_succ',map_mul,RingAut.mul_apply,← sub_add_sub_cancel _ (ρ (a^n) x) x]
    exact (W.valuation.map_add _ _).trans_lt (max_lt
      ((h _ ((map_ne_zero_iff _ (ρ _).injective).mpr hx)).trans_le c) ih)

theorem finite_trivial (h : ∀ z : N, z ≠ 0 → W.valuation (ρ a z - z) < W.valuation z)
    {n : ℕ} (eq : a^n = 1) (unit : W.valuation (n:N) = 1) : ρ a = 1 := by
  refine RingEquiv.ext fun x => ?_
  change ρ a x = x
  by_contra ne
  let y := ρ a x - x
  have ny : y ≠ 0 := sub_ne_zero.mpr ne
  have t (m : ℕ) : W.valuation ((ρ (a^m) x - x) - (m:N)*y) < W.valuation y := by
    induction m with
    | zero => simpa using W.valuation.pos_iff.mpr ny
    | succ m ih =>
      have d := finite_strict h y m ny
      have w := (W.valuation.map_add _ _).trans_lt (max_lt d ih)
      rw [show ρ (a^m) y - y + (ρ (a^m) x - x - m*y) = ρ (a^(m+1)) x - x - ↑(m+1)*y by
        rw [pow_succ,map_mul,RingAut.mul_apply,Nat.cast_add,Nat.cast_one]
        unfold y
        rw [map_sub]
        ring] at w
      exact w
  have z := t n
  rw [eq,map_one,RingAut.one_apply,sub_self,zero_sub,Valuation.map_neg,map_mul,unit,one_mul] at z
  exact (lt_irrefl _ z).elim

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
