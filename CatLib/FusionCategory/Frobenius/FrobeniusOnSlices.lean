/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:58:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CompactCusps

/-! # Two Frobenius actions on a common finite slice -/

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

theorem Slice.frobenius (D : Slice π C) (a : Model p V W π)
    (s : Stage p N H C m) (tr : Transcendental l z) (b : Fiber V W x l z)
    (φ' : Semi z φ τ) (pow : ∀ v, τ v = v^q)
    (c : Coord x t) (h : Semi x α σ) (d : Acts x α r q) (u : Centered k t α) :
    ∃ g : lifts l z (c.param b) φ,
      Paired (D.reduced b) (D.restrict a.toTower s h) (g.val.toRingEquiv * φ) := by
  obtain ⟨U,k',m',j⟩ := u
  obtain ⟨y,e⟩ := c.choose a.gauss s.pos
  obtain ⟨R,f,n,test⟩ := D.at_point c a s b k' m' y e
  have l' : R.valuation (c.param b) < 1 := by
    rw [← c.argument b e,map_pow]
    exact pow_lt_one₀ zero_le n s.pos.ne'
  have F := D.model s a
  have := D.finite
  let Y : D.L := ⟨_,D.root s a.toTower a.tr c e⟩
  have r' := D.acts a.toTower s h d
  have val : α y.val ∈ W := r'.stable F.gal F.gauss (F.stable a.cof) Y y.2
  let y' : W := ⟨_,val⟩
  have er : y'.val ^ m = t := by
    change α y.val ^ m = t
    rw [← map_pow,e,c.fixed α h.on_x]
  obtain ⟨β,sc,v,w,o⟩ := prescribed_power tr (c.point b) f l'
    (c.argument b e) (c.argument b er) τ pow
  have semi : Semi z β τ := ⟨v,fun i => by rw [pow,sc]⟩
  obtain ⟨g,tg⟩ := φ'.coset semi
  refine ⟨⟨g,show Centered l (c.param b) (g.toRingEquiv * φ) from
    tg.symm ▸ (show Centered l (c.param b) β from ⟨R,f,l',o.stable⟩)⟩,?_⟩
  change Paired _ _ (g.toRingEquiv * φ)
  rw [tg]
  apply test _ _ _ _ r' _ sc _ o
  · intro v l
    rw [D.restrict_apply]
    exact (preserves_small j _).mpr l
  intro v w' e' t'
  rw [D.restrict_apply,e'] at t'
  exact (congrArg b.red (show w' = y' from Subtype.ext t'.symm)).trans w.symm

omit [IsAlgClosed L] [Algebra.IsAlgebraic (Base l z) L] [IsAlgClosed l] [Infinite l] in
theorem Comparison.paired_act (v : Comparison π b η) (a : Model p V W π) (s : Stage p N H C m)
    (D : Slice π C) (h : Semi x α σ) (β : Semi z φ τ)
    (F : P →* P) (eq : ∀ g, π (h.act g) = F (π g))
    (t : Paired (D.reduced b) (D.restrict a.toTower s h) φ)
    (w : Γ l z) : (F (η w))⁻¹ * η (β.act w) ∈ C := by
  obtain ⟨g,e⟩ := b.lift w
  have l : b.linked g.val w := ⟨g.2,e⟩
  have p := (t.mul (D.linked b l)).mul t.inv
  rw [← D.restrict_conj,← β.act_equiv] at p
  rw [v.agrees l,← eq]
  exact v.modulo a s D (g := h.act g.val) (h := β.act w) p

omit [IsAlgClosed L] [Algebra.IsAlgebraic (Base l z) L] [IsAlgClosed l] [Infinite l] in
theorem Comparison.paired_ratio (v : Comparison π b η) (a : Model p V W π)
    (s : Stage p N H C m) (D : Slice π C) (h : Semi x α σ)
    (δ : Γ k x) (g j : Γ l z)
    (u : Paired (D.reduced b) (D.restrict a.toTower s h) (g.toRingEquiv * φ))
    (w : Paired (D.reduced b) (D.restrict a.toTower s (h.left δ)) (j.toRingEquiv * φ)) :
    (π δ)⁻¹ * η (j * g⁻¹) ∈ C := by
  have p := w.mul u.inv
  rw [D.restrict_left a.toTower s h δ,mul_inv_cancel_right,mul_inv_rev,← mul_assoc,mul_inv_cancel_right] at p
  exact v.modulo a s D (g := δ) (h := j*g⁻¹) p

omit [IsGalois (Base k x) N] [IsAlgClosed k] [IsAlgClosed N] [CharZero k]
  [CharP (ResidueField V) p] [Infinite (ResidueField V)] in
theorem Acts.left (d : Acts x α r q) (g : Γ k x) : Acts x (g.toRingEquiv * α) r q :=
  ⟨(congrArg g d.fixes).trans (fixes_x g),
    fun v => (congrArg g (d.onScalars v)).trans (fixes_scalar g _),d.positive,d.reduces⟩

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
