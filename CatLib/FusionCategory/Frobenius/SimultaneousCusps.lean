/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:59:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FrobeniusOnSlices

/-! # Simultaneous comparison at two prescribed cusps -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set Arrangement MvPolynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W U : ValuationSubring N} {ρ : G →* RingAut N}
    {x t y u r : N} {m : ℕ}

variable {l L : Type} [Field l] [Field L] [Algebra l L] {z : L}
variable {P : ProfiniteGrp.{0}} {p : ℕ} {π : Γ k x →* P}
  {H C : OpenNormalSubgroup P}
variable {b : Fiber V W x l z} {η : Γ l z →* P}
variable {σ : RingAut k} {α : RingAut N}
variable [IsGalois (Base k x) N] [IsAlgClosed k] [IsAlgClosed N] [CharZero k]
  [CharP (ResidueField V) p] [Infinite (ResidueField V)]
variable [IsAlgClosed L] [Algebra.IsAlgebraic (Base l z) L] [IsAlgClosed l] [Infinite l]
    {q : ℕ} {τ : RingAut l} {φ : RingAut L} {r : V →+* V}

set_option backward.isDefEq.respectTransparency true in
theorem Comparison.simultaneous (v : Comparison π b η) (a : Model p V W π)
    (tr : Transcendental l z) (pow : ∀ d, τ d = d^q)
    (h : Semi x α σ) (d : Acts x α r q)
    (F : P →* P) (eq : ∀ g, π (h.act g) = F (π g))
    (δ : Γ k x) (c : Coord x t) (c' : Coord x u)
    (h₀ : Centered k t α) (h₁ : Centered k u (δ.toRingEquiv * α)) :
    ∃ (β : RingAut L) (γ : Γ l z) (e : Semi z β τ),
      Centered l (c.param b) β ∧ Centered l (c'.param b) (γ.toRingEquiv * β) ∧
      η γ = π δ ∧ ∀ w, η (e.act w) = F (η w) := by
  obtain ⟨μ,j,k⟩ := shifts tr tr τ
  have φ' : Semi z μ τ := ⟨k,j⟩
  let T := lifts l z (c.param b) μ
  let S := lifts l z (c'.param b) μ
  have : CompactSpace T := isCompact_iff_compactSpace.mp (compact_lifts tr (c.point b) φ')
  have : CompactSpace S := isCompact_iff_compactSpace.mp (compact_lifts tr (c'.point b) φ')
  let f (w : Option (Γ l z)) (a : T × S) := match w with
    | none => (π δ)⁻¹ * η (a.2.val * a.1.val⁻¹)
    | some w => (F (η w))⁻¹ * η (a.1.val * φ'.act w * a.1.val⁻¹)
  have cf (w) : Continuous (f w) := by
    have y : Continuous fun a : T × S => a.1.val := continuous_subtype_val.comp continuous_fst
    have j : Continuous fun a : T × S => a.2.val := continuous_subtype_val.comp continuous_snd
    cases w with
    | none => exact continuous_const.mul (v.continuous.comp (j.mul y.inv))
    | some g =>
      exact continuous_const.mul (v.continuous.comp
        ((y.mul (continuous_const (y := φ'.act g))).mul y.inv))
  have sol (H : OpenNormalSubgroup P) : ∃ r : T × S, ∀ i, f i r ∈ H := by
    obtain ⟨C,m,s⟩ := a.stage H
    obtain ⟨D⟩ := slice π C
    obtain ⟨g,x⟩ := D.frobenius a s tr b φ' pow c h d h₀
    obtain ⟨i,y⟩ := D.frobenius a s tr b φ' pow c' (h.left δ) (d.left δ) h₁
    refine ⟨(g,i),fun w => s.le ?_⟩
    cases w with
    | none => exact v.paired_ratio a s D h δ g.val i.val x y
    | some w =>
      have u := v.paired_act a s D h (φ'.left g.val) F eq x w
      rw [φ'.act_left] at u
      exact u
  obtain ⟨⟨g,i⟩,l⟩ := compact_zero f cf sol
  refine ⟨_,i.val*g.val⁻¹,φ'.left g.val,g.2,?_,(inv_mul_eq_one.mp (l none)).symm,fun w => ?_⟩
  · have r : (i.val * g.val⁻¹).toRingEquiv * (g.val.toRingEquiv * μ) = i.val.toRingEquiv * μ := by
      change i.val.toRingEquiv * g.val.toRingEquiv⁻¹ * (g.val.toRingEquiv * μ) = _
      rw [mul_assoc,inv_mul_cancel_left]
    rw [r]
    exact i.2
  rw [φ'.act_left]
  exact (inv_mul_eq_one.mp (l (some w))).symm

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
