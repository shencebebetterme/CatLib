/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:39:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BoundedOrbits
public import CatLib.FusionCategory.Frobenius.FreeOpen

/-! # Separating the residue maps on a common integral ring -/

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

def Distinct (ρ : G →* RingAut N) (W : ValuationSubring N) : Prop :=
  ∀ g, (∀ z ∈ bounded ρ W, W.valuation (ρ g z - z) < 1) → g = 1

def Separates (ρ : G →* RingAut N) (W : ValuationSubring N) (z : N) : Prop :=
  ∀ g h, g ≠ h → W.valuation (ρ g z - ρ h z) = 1

variable {g h : G}

theorem bounded_sub (hx : x ∈ bounded ρ W) (g h : G) :
    W.valuation (ρ g x - ρ h x) ≤ 1 :=
  (W.valuation_le_one_iff _).mpr (W.toSubring.sub_mem (bounded_iff.mp hx g) (bounded_iff.mp hx h))

theorem Distinct.pair (d : Distinct ρ W) (ne : g ≠ h) :
    ∃ x ∈ bounded ρ W, W.valuation (ρ g x - ρ h x) = 1 := by
  by_contra! t
  apply ne
  apply mul_inv_eq_one.mp
  apply d
  intro z hz
  have e := t _ (bounded_stable h⁻¹ _ hz)
  rw [← RingAut.mul_apply,← map_mul,← RingAut.mul_apply (ρ h),← map_mul,
    mul_inv_cancel,map_one,RingAut.one_apply] at e
  have le := bounded_sub hz (g*h⁻¹) 1
  rw [map_one,RingAut.one_apply] at le
  exact le.lt_of_ne e

theorem ManyUnits.adjust [Finite G] (u : ManyUnits ρ W)
    (hx : x ∈ bounded ρ W) (hy : y ∈ bounded ρ W) :
    ∃ z ∈ bounded ρ W, ∀ g h, W.valuation (ρ g x - ρ h x) = 1 ∨
      W.valuation (ρ g y - ρ h y) = 1 → W.valuation (ρ g z - ρ h z) = 1 := by
  obtain ⟨T,t,m,b,d⟩ := u
  let B (i : G × G) := ρ i.1 x - ρ i.2 x
  let C (i : G × G) := ρ i.1 y - ρ i.2 y
  let S (i : G × G) := {a ∈ T | W.valuation (C i) = 1 ∧ W.valuation (B i + a*C i) < 1}
  have fin (i) : (S i).Finite := Set.Subsingleton.finite (by
    rintro a ⟨ha,hc,ma⟩ c ⟨hc',_,mc⟩
    by_contra ne
    have e := W.valuation.map_add (B i + a*C i) (-(B i + c*C i))
    rw [← sub_eq_add_neg,add_sub_add_left_eq_sub,← sub_mul,map_mul,d _ ha _ hc' ne,hc,
      one_mul,Valuation.map_neg] at e
    exact (max_lt ma mc).not_ge e)
  obtain ⟨c,hc,l⟩ := t.exists_notMem_finite (finite_iUnion fin)
  have cv : c ∈ bounded ρ W := bounded_iff.mpr fun g =>
    (W.valuation_le_one_iff _).mp (by rw [m hc g,b c hc])
  have hz := (bounded ρ W).add_mem hx ((bounded ρ W).mul_mem cv hy)
  refine ⟨_,hz,fun g h e => le_antisymm (bounded_sub hz _ _) ?_⟩
  rw [map_add,map_add,map_mul,map_mul,m hc g,m hc h,
    add_sub_add_comm,← mul_sub]
  by_cases eq : W.valuation (ρ g y - ρ h y) = 1
  · exact le_of_not_gt fun v => l (mem_iUnion.mpr ⟨(g,h),hc,eq,v⟩)
  have a := e.resolve_right eq
  rw [W.valuation.map_add_eq_of_lt_left (by
    rw [map_mul,b c hc,one_mul,a]; exact (bounded_sub hy g h).lt_of_ne eq),a]

theorem Distinct.all [Finite G] (d : Distinct ρ W) (u : ManyUnits ρ W) :
    ∃ z ∈ bounded ρ W, Separates ρ W z := by
  let _ := Fintype.ofFinite G
  suffices ∀ s : Finset (G × G), ∃ z ∈ bounded ρ W, ∀ i ∈ s,
      i.1 ≠ i.2 → W.valuation (ρ i.1 z - ρ i.2 z) = 1 by
    obtain ⟨z,hz,t⟩ := this Finset.univ
    exact ⟨z,hz,fun g h => t (g,h) (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0,Subring.zero_mem _,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨x,hx,v⟩ := ih
    by_cases e : a.1 = a.2
    · refine ⟨x,hx,fun i hi ne => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | l
      · exact (ne e).elim
      exact v i l ne
    obtain ⟨y,hy,c⟩ := d.pair e
    obtain ⟨z,hz,r⟩ := u.adjust hx hy
    refine ⟨z,hz,fun i hi ne => r _ _ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | l
    · exact Or.inr c
    exact Or.inl (v i l ne)

def UnramifiedAt (ρ : G →* RingAut N) (S : Subring N) : Prop :=
  ∀ (L : Type) [Field L] (ψ : S →+* L) (g : G),
    (∀ x y : S, ρ g x = y → ψ x = ψ y) → g = 1

theorem Distinct.free [Finite G] (d : Distinct ρ W) (u : ManyUnits ρ W) :
    UnramifiedAt ρ (bounded ρ W) := by
  intro L _ ψ g h
  by_contra ne
  obtain ⟨z,hz,t⟩ := d.all u
  let b : bounded ρ W := ⟨_,hz⟩
  let c : bounded ρ W := ⟨_,bounded_stable g _ hz⟩
  have r (a) : W.valuation (ρ a (ρ g z - z)) = 1 := by
    rw [map_sub,← RingAut.mul_apply,← map_mul]
    exact t _ _ (by simpa using ne)
  have iv : (ρ g z-z)⁻¹ ∈ bounded ρ W := bounded_iff.mpr fun a =>
    (W.valuation_le_one_iff _).mp (by rw [map_inv₀,map_inv₀,r,inv_one])
  have nz : ρ g z - z ≠ 0 := by
    intro v
    have q := r 1
    rw [v,map_zero,map_zero] at q
    exact zero_ne_one q
  have unit : IsUnit (c-b) := IsUnit.of_mul_eq_one ⟨_,iv⟩ (Subtype.ext (mul_inv_cancel₀ nz))
  exact (unit.map ψ).ne_zero (by rw [map_sub,h b c rfl,sub_self])

theorem distinct_of_power [Finite G] (inj : Injective ρ)
    (s : Scales ρ W) (u : ManyUnits ρ W)
    [CharP (ResidueField W) p]
    (pow : ∀ g, (∀ z ∈ bounded ρ W, W.valuation (ρ g z - z) < 1) →
      ∃ n : ℕ, g ^ n = 1 ∧ ¬ p ∣ n) : Distinct ρ W := by
  intro g t
  obtain ⟨n,eq,nd⟩ := pow g t
  have unit : IsUnit (n:W) := by
    rw [← residue_ne_zero_iff_isUnit,map_natCast,Ne,CharP.cast_eq_zero_iff]
    exact nd
  have val : W.valuation (n:N) = 1 := by
    simpa using (W.valuation_eq_one_iff _).mp unit
  apply inj
  rw [map_one]
  exact finite_trivial (fun _ h => s.strict u t h) eq val

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
