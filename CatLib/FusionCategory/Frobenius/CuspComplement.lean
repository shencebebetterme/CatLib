/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:26:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PrescribedCusp

/-! # Unramified action on the complement of the marked points -/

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

open ValuedDescent

theorem fixes_root (inert : ∀ a ∈ P, P.valuation (β a - a) < 1)
    {b : L} (fix : β (b ^ m) = b ^ m) (pos : 0 < m)
    (u : P.valuation (b ^ m) = 1) (cop : (m:ResidueField P) ≠ 0) : β b = b := by
  have v : P.valuation b = 1 := (pow_left_inj₀ zero_le zero_le pos.ne').mp
    (by rw [← map_pow,one_pow,u])
  have mem : b ∈ P := (P.valuation_le_one_iff _).mp v.le
  have s := inert _ mem
  have t : β b ∈ P := (P.valuation_le_one_iff _).mp
    (by simpa using (P.valuation.map_add _ _).trans (max_le s.le v.le))
  rw [map_pow] at fix
  have eq : residue P ⟨_,t⟩ = residue P ⟨_,mem⟩ := by
    rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff,P.valuation_lt_one_iff]; exact s
  have n := (residue_ne_zero_iff_isUnit (⟨b,mem⟩ : P)).mpr ((P.valuation_eq_one_iff _).mpr v)
  exact congrArg Subtype.val (root_unique (Subtype.ext fix) eq n cop)

theorem off_center
    (v : D ≤ W.toSubring) (incl : D ≤ (refineAt W (P.comap ι)).toSubring)
    (free : UnramifiedAt ρ (integralRing D)) (g : G) (e : Matches ι (ρ g) β)
    (inert : ∀ a ∈ P, P.valuation (β a - a) < 1) : g = 1 := by
  let a := ι.comp (reduce (int_le v))
  have m (x : integralRing D) : a x ∈ P :=
    (refineAt_mem W (P.comap ι) ⟨_,int_le v x.2⟩).mp (int_le incl x.2)
  apply free _ ((residue P).comp (a.codRestrict P.toSubring m))
  intro x y t
  have r : a y = β (a x) := e ⟨_,int_le v x.2⟩ ⟨_,int_le v y.2⟩ t
  rw [RingHom.comp_apply,RingHom.comp_apply,eq_comm,← sub_eq_zero,← map_sub,
    residue_eq_zero_iff,P.valuation_lt_one_iff]
  change P.valuation (a y - a x) < 1
  rw [r]
  exact inert _ (m x)

theorem Layer.off [Finite G] [IsAlgClosed k] [Infinite (ResidueField V)]
    (l : Layer V W ρ x) (cof : Cofinal V) (pos : 0 < m) (root : y ^ m = x)
    (hor : Kummer k ρ y) (cop : (m:ResidueField P) ≠ 0)
    (c : ∀ d, β (ι (l.gauss.above.embed d)) = ι (l.gauss.above.embed d))
    (sc : ∀ d, ι (l.gauss.above.embed d) ∈ P)
    (v : β (ι (atResidue l.gauss.vars ())) = ι (atResidue l.gauss.vars ()))
    (t : P.valuation (ι (atResidue l.gauss.vars ())) = 1)
    (u : P.valuation (1 - ι (atResidue l.gauss.vars ())) = 1)
    (inert : ∀ a ∈ P, P.valuation (β a - a) < 1) :
    Matches ι 1 β := by
  let d := l.tests .zero pos root hor
  let z : W := ⟨_,d.gauss.vars ()⟩
  have e : ι (residue W z) ^ m = ι (atResidue l.gauss.vars ()) := by
    rw [← map_pow,← map_pow]; exact congrArg (ι ∘ residue W) (Subtype.ext root)
  have r : β (ι (residue W z)) = ι (residue W z) :=
    fixes_root inert (by rw [e,v]) pos (by rw [e,t]) cop
  let O := refineAt W (P.comap ι)
  have incl : chart V y x ≤ O.toSubring := by
    apply chart_le
    · intro a
      apply (refineAt_mem W _ (l.gauss.above.i a)).mpr
      rw [← l.gauss.above.embed_spec]
      exact sc _
    · apply (refineAt_mem W _ z).mpr
      apply (P.valuation_le_one_iff _).mp
      rw [← pow_le_one_iff_of_nonneg zero_le pos.ne',← map_pow,e,t]
    let b : W := ⟨_,d.below (inv_coord_mem V y x)⟩
    have n : 1-x ≠ 0 := fun e => l.tr (by rw [← sub_eq_zero.mp e]; exact isAlgebraic_one)
    have j : (1 - ι (atResidue l.gauss.vars ())) * ι (residue W b) = 1 := by
      rw [atResidue,← map_one ι,← map_sub,← map_mul,← map_one (residue W),← map_sub,← map_mul]
      exact (congrArg (ι ∘ residue W) (show _ = (1:W) from Subtype.ext
        (mul_inv_cancel₀ n))).trans (by simp)
    apply (refineAt_mem W _ b).mpr
    apply (P.valuation_le_one_iff _).mp
    rw [eq_inv_of_mul_eq_one_right j,map_inv₀,u,inv_one]
  have st : Stable (ρ.comp (keeps ρ (pt y)).subtype) W.toSubring := fun g => l.stable cof g.val
  have a : Acts x (1 : RingAut N) (RingHom.id V) 1 :=
    ⟨rfl,fun _ => rfl,by decide,fun _ => (pow_one _).symm⟩
  obtain ⟨h,j⟩ := match_away (ι := ι) (β := β) d.gauss d.over st (fun _ m => m) a
    (fun b => (c b).trans (pow_one _).symm) fun v w p q => by
      rw [show v = z from Subtype.ext p,show w = z from Subtype.ext q.symm,r]
  rw [one_mul] at j
  have m := off_center d.below incl d.free h j inert
  rwa [m,map_one] at j

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
