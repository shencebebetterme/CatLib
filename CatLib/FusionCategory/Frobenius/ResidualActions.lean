/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:47:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ResidualGraph

/-! # Comparing finite actions with the specialization homomorphism -/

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
variable (b : Fiber V W x l z)

structure Paired (ι : ResidueField W →+* L) (α : RingAut N) (β : RingAut L) : Prop where
  sends : ∀ u ∈ W, α u ∈ W
  eq : Matches ι α β

namespace Paired
variable {ι : ResidueField W →+* L} {α γ : RingAut N} {β δ : RingAut L}

theorem mul (h : Paired ι α β) (j : Paired ι γ δ) : Paired ι (α*γ) (β*δ) := by
  refine ⟨fun u m => h.sends _ (j.sends u m),fun u v e => ?_⟩
  let w : W := ⟨_,j.sends _ u.2⟩
  exact (h.eq w v e).trans (congrArg β (j.eq u w rfl))

theorem small (h : Paired ι α β) {a : N} (u : W.valuation a < 1) :
    W.valuation (α a) < 1 := by
  let r : W := ⟨_,(W.valuation_le_one_iff _).mp u.le⟩
  let t : W := ⟨_,h.sends _ r.2⟩
  have e := h.eq r t rfl
  rw [(residue_eq_zero_iff r).mpr ((W.valuation_lt_one_iff r).mpr u),map_zero,map_zero] at e
  exact (W.valuation_lt_one_iff t).mp ((residue_eq_zero_iff t).mp
    ((map_eq_zero_iff _ ι.injective).mp e))

theorem inv (h : Paired ι α β) : Paired ι α⁻¹ β⁻¹ := by
  refine ⟨fun u m => ?_,fun u v e =>
    β.eq_symm_apply.mpr (h.eq v u (α.symm_apply_eq.mp e).symm).symm⟩
  rw [← W.valuation_le_one_iff]
  by_contra! a
  have l := h.small (show W.valuation (α⁻¹ u)⁻¹ < 1 by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ a)
  rw [map_inv₀,show α (α⁻¹ u) = u from α.apply_symm_apply _,map_inv₀] at l
  have n : u ≠ 0 := by intro e; simp [e] at a
  exact l.not_ge ((one_le_inv₀ (W.valuation.pos_iff.mpr n)).mpr ((W.valuation_le_one_iff _).mpr m))

end Paired

namespace Slice

variable (D : Slice π C)

def reduced : ResidueField (W.comap D.i) →+* L :=
  (b.is_placed.comp D.i).residue_map.choose

theorem reduced_eq (u : W.comap D.i) :
    D.reduced b (residue _ u) = b.red (inside W D.i u) :=
  (b.is_placed.comp D.i).residue_map.choose_spec u

theorem reduced_const (g : Gauss V (W.comap D.i) (pt D.X)) (d : ResidueField V) :
    D.reduced b (g.above.embed d) = algebraMap l L (b.e d) := by
  obtain ⟨a,rfl⟩ := residue_surjective d
  rw [g.above.embed_spec,D.reduced_eq]
  exact b.on_const _

theorem reduced_coord (g : Gauss V (W.comap D.i) (pt D.X)) :
    D.reduced b (atResidue g.vars ()) = z :=
  (D.reduced_eq b ⟨_,g.vars ()⟩).trans b.on_x

theorem linked {a : Γ k x} {h : Γ l z} (t : b.linked a h) :
    Paired (D.reduced b) (D.τ (D.π a)) h.toRingEquiv := by
  refine ⟨fun u m => ?_,fun u v e => ?_⟩
  · change D.i (D.τ (D.π a) u) ∈ W
    rw [D.action_eq]
    exact (t.1 _).mpr m
  rw [D.reduced_eq,D.reduced_eq]
  exact t.2 _ _ ((D.action_eq a u.val).symm.trans (congrArg D.i e))

end Slice

variable {b} {η : Γ l z →* P}
variable [IsGalois (Base k x) N] [IsAlgClosed k] [IsAlgClosed N] [CharZero k]
  [CharP (ResidueField V) p] [Infinite (ResidueField V)]

namespace Comparison

set_option backward.isDefEq.respectTransparency true in
theorem modulo (q : Comparison π b η) (a : Model p V W π) (s : Stage p N H C m)
    (D : Slice π C) {g : Γ k x} {h : Γ l z}
    (e : Paired (D.reduced b) (D.τ (D.π g)) h.toRingEquiv) :
    (π g)⁻¹ * η h ∈ C := by
  have := D.finite
  obtain ⟨j,w⟩ := b.lift h
  have link : b.linked j.val h := ⟨j.2,w⟩
  have t := e.inv.mul (D.linked b link)
  rw [← map_inv,← map_mul,← map_inv,← map_mul,inv_mul_cancel] at t
  rw [q.agrees link,← map_inv,← map_mul,← D.detects a.toTower]
  have r := D.model s a
  exact r.vertical.kill (r.stable a.cof) (q := D.reduced b)
    (fun u => t.eq u _ rfl)

theorem off (q : Comparison π b η) (a : Model p V W π) {h : Γ l z} (v : h ∈ outside l z) :
    η h = 1 := by
  obtain ⟨R,c,e,f,u⟩ := v
  apply all_open
  intro H
  obtain ⟨C,m,s⟩ := a.stage H
  obtain ⟨D⟩ := slice π C
  have := D.finite
  have F := D.model s a
  have d : (m : ResidueField R) ≠ 0 := by
    have nz : (m : ResidueField V) ≠ 0 := (CharP.cast_eq_zero_iff (ResidueField V) p m).not.mpr s.cop
    have nz' := (map_ne_zero_iff _ b.e.injective).mpr nz
    rw [map_natCast] at nz'
    simpa only [map_natCast] using (map_ne_zero_iff _ c.map.injective).mpr nz'
  obtain ⟨y,root⟩ := IsAlgClosed.exists_pow_nat_eq x s.pos
  let Y : D.L := ⟨_,D.root s a.toTower a.tr .zero root⟩
  have eq : Y^m = D.X := Subtype.ext root
  have hor := tame_root F.gal (show D.X ≠ 0 from fun j =>
    F.tr (by rw [j]; exact isAlgebraic_zero)) s.pos (D.pow s) eq
  have t : Matches (D.reduced b) 1 h.toRingEquiv :=
    F.off a.cof s.pos eq hor d
      (fun j => by rw [D.reduced_const b F.gauss]; exact fixes_scalar h _)
      (fun j => by rw [D.reduced_const b F.gauss]; exact c _)
      (by rw [D.reduced_coord b F.gauss]; exact fixes_x h)
      (by rw [D.reduced_coord b F.gauss]; exact e)
      (by rw [D.reduced_coord b F.gauss]; exact f) u.2
  have t' : Paired (D.reduced b) (D.τ (D.π 1)) h.toRingEquiv := by
    rw [map_one,map_one]
    exact ⟨fun _ m => m,t⟩
  simpa only [map_one,inv_one,one_mul] using s.le (q.modulo a s D (g := 1) (h := h) t')

end Comparison

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
