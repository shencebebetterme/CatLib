/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:25:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CuspAction
public import CatLib.FusionCategory.Frobenius.VerticalLifts

/-! # Comparing horizontal and special actions over a common root -/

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


variable {q : ℕ} {α : RingAut N} {s : V →+* V}

variable {L : Type} [Field L] {β : RingAut L} {ι : ResidueField W →+* L}
    {P : ValuationSubring L} {D : Subring N}

def Matches (ι : ResidueField W →+* L) (α : RingAut N) (β : RingAut L) : Prop :=
  ∀ a b : W, α a.val = b.val → ι (residue W b) = β (ι (residue W a))

theorem match_away [Finite G] (g : Gauss V W (pt y)) (gal : Over ρ (fixedField k (pt y)))
    (st : Stable ρ W.toSubring) (m : ∀ x ∈ W, α x ∈ W)
    (a : Acts t α s q)
    (c : ∀ d, β (ι (g.above.embed d)) = ι (g.above.embed d) ^ q)
    (v : ∀ z w : W, z.val = y → α y = w.val → ι (residue W w) = β (ι (residue W z))) :
    ∃ h, Matches ι (α * ρ h) β := by
  let f := ι.comp (residue W)
  let b : W →+* W := (α.toRingHom.comp W.subtype).codRestrict W.toSubring (fun z => m _ z.2)
  have e (d : V) : (β.toRingHom.comp f) (g.above.i d) = (f.comp b) (g.above.i d) := by
    change β (ι (residue W (g.above.i d))) = ι (residue W (b (g.above.i d)))
    rw [← g.above.embed_spec,c,show b (g.above.i d) = g.above.i (s d) from Subtype.ext
      (a.onScalars d),← g.above.embed_spec,a.reduces,map_pow,map_pow]
  have j (i) : (β.toRingHom.comp f) ⟨_,g.vars i⟩ = (f.comp b) ⟨_,g.vars i⟩ :=
    (v ⟨_,g.vars i⟩ (b ⟨_,g.vars i⟩) rfl rfl).symm
  have n (z : W) (u : W.valuation z.val = 1) : f.comp b z ≠ 0 :=
    (((W.valuation_eq_one_iff z).mpr u).map (f.comp b)).ne_zero
  obtain ⟨h,eq⟩ := g.match_lifts gal st e j n
  exact ⟨h,fun x z r => (congrArg f (show z = b (st.action h x) from
    Subtype.ext r.symm)).trans (eq x)⟩

theorem Cusp.action (a : Cusp V U D) (h : constants k U)
    (u : Acts t α s q) (k : ∀ z, U.valuation z < 1 → U.valuation (α z) < 1)
    {c d : D} (eq : α c.val = d.val) : a.special d = a.special c ^ q := by
  have l := k _ (a.small c)
  rw [map_sub,eq,u.onScalars] at l
  have r := (U.valuation.map_sub _ _).trans_lt (max_lt l (a.small d))
  rw [sub_sub_sub_cancel_left,← map_sub] at r
  have j : a.eval d = s (a.eval c) := Subtype.ext (by
    by_contra ne
    exact r.ne (h.val (sub_ne_zero.mpr ne)))
  rw [special,RingHom.comp_apply,j,u.reduces]
  rfl

structure CenterAt (a : Cusp V U D) (v : D ≤ W.toSubring) (ι : ResidueField W →+* L)
    (i : ResidueField V →+* L) (P : ValuationSubring L) : Prop where
  coeff : ∀ d, i d ∈ P
  point : ∀ z, P.valuation (ι (reduce v z) - i (a.special z)) < 1

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
