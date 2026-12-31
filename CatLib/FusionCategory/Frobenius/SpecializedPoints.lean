/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:22:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalizedPoints
public import CatLib.FusionCategory.Frobenius.PartialEvaluations

/-! # Evaluating integral elements after two specializations -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Detectors

open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension Mixed
variable {S L K E : Type} [CommRing S] [Field L] [Field K] [Field E] {p : ℕ} {j : S →+* K}
open Axis IsLocalRing
variable {u : S →+* E} {N : Type} [Field N] {W : ValuationSubring N} {x y : N}
    {D : Subring N} (a : LocalPoint j u p) (ψ : W →+* K)

namespace LocalPoint

def ring : Subring N := (a.A.comap ψ).map W.subtype

theorem in_ring : x ∈ a.ring ψ ↔ ∃ h : x ∈ W, ψ ⟨x,h⟩ ∈ a.A := by
  constructor
  · rintro ⟨⟨x,h⟩,m,rfl⟩
    exact ⟨h,m⟩
  rintro ⟨h,m⟩
  exact ⟨⟨x,h⟩,m,rfl⟩

theorem below : a.ring ψ ≤ W.toSubring := fun _ m => ((a.in_ring ψ).mp m).choose

def down : a.ring ψ →+* a.A :=
  (ψ.comp (Subring.inclusion (a.below ψ))).codRestrict a.A fun x =>
    ((a.in_ring ψ).mp x.2).choose_spec

def evaluate : PartialMap N E := ⟨a.ring ψ,a.value.comp (a.down ψ)⟩

theorem regular (m : x ∈ W) {s} (r : ψ ⟨_,m⟩ = j s) :
    x ∈ (a.evaluate ψ).dom ∧ (a.evaluate ψ).val x = u s := by
  have h := (a.in_ring ψ).mpr ⟨m,by rw [r]; exact a.contains _⟩
  refine ⟨h,((a.evaluate ψ).on_mem h).trans ?_⟩
  exact (congrArg a.value (show a.down ψ ⟨x,h⟩ = a.i s from Subtype.ext r)).trans
    (a.at_base s)

theorem unit (m : x ∈ W) (v : x⁻¹ ∈ W) {s} (r : ψ ⟨_,m⟩ = j s) (nz : u s ≠ 0) :
    x⁻¹ ∈ (a.evaluate ψ).dom := by
  by_cases z : x = 0
  · rw [z,inv_zero]; exact (a.evaluate ψ).dom.zero_mem
  have t : ψ ⟨_,v⟩ = (j s)⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [← r,← map_mul,show (⟨_,v⟩ : W) * ⟨_,m⟩ = 1 from Subtype.ext (inv_mul_cancel₀ z),map_one])
  exact (a.in_ring ψ).mpr ⟨v,t.symm ▸ a.inverse _ nz⟩

theorem integral (h : D ≤ (a.evaluate ψ).dom) : integralRing D ≤ (a.evaluate ψ).dom := by
  have d : D ≤ W.toSubring := h.trans (a.below ψ)
  let i := Subring.inclusion d
  let w := (a.down ψ).comp (Subring.inclusion (show D ≤ a.ring ψ from h))
  intro x m
  have t := int_le d m
  have q : i.IsIntegralElem ⟨x,t⟩ := RingHom.IsIntegralElem.of_map W.subtype_injective m
  have e : IsIntegral a.A (ψ ⟨x,t⟩) := RingHom.IsIntegralElem.of_comp
    (f := w) (g := a.A.subtype) (q.map ψ)
  exact (a.in_ring ψ).mpr ⟨t,a.closed _ e⟩

end LocalPoint

variable (U : ValuationSubring E)

def centerRing : Subring N :=
  let f := a.evaluate ψ
  (U.toSubring.comap f.hom).map f.dom.subtype

theorem mem_center :
    x ∈ centerRing a ψ U ↔ x ∈ (a.evaluate ψ).dom ∧ (a.evaluate ψ).val x ∈ U := by
  constructor
  · rintro ⟨⟨x,h⟩,m,rfl⟩
    exact ⟨h,by change (a.evaluate ψ).val x ∈ U; rw [(a.evaluate ψ).on_mem h]; exact m⟩
  rintro ⟨h,m⟩
  exact ⟨⟨x,h⟩,by rw [(a.evaluate ψ).on_mem h] at m; exact m,rfl⟩

theorem center_integral (h : D ≤ centerRing a ψ U) : integralRing D ≤ centerRing a ψ U := by
  have le : D ≤ (a.evaluate ψ).dom := fun _ m => ((mem_center _ _ _).mp (h m)).1
  intro x i
  have t := a.integral ψ le i
  exact (mem_center _ _ _).mpr ⟨t,(a.evaluate ψ).integral le
    (fun _ m => ((mem_center _ _ _).mp (h m)).2) t i⟩

def centerMap (h : D ≤ centerRing a ψ U) : D →+* U :=
  let t : D ≤ (a.evaluate ψ).dom := fun _ m => ((mem_center _ _ _).mp (h m)).1
  ((a.evaluate ψ).restrict t).codRestrict U.toSubring fun x => by
    rw [PartialMap.restrict_apply]
    exact ((mem_center _ _ _).mp (h x.2)).2

theorem center_equivariant [ExpChar E p]
    (g : K ≃+* K) (t : E ≃+* E) (σ : N ≃+* N)
    (h : ∀ s, ∃ s', j s' = g (j s) ∧ u s' = t (u s))
    (move : ∀ x y : W, σ x.val = y.val → ψ y = g (ψ x))
    (small : ∀ v ∈ U, U.valuation (t v - v) < 1)
    (l : D ≤ centerRing a ψ U) (x y : D) (e : σ x.val = y.val) :
    residue U (centerMap a ψ U l x) = residue U (centerMap a ψ U l y) := by
  have d : D ≤ a.ring ψ := fun _ m => ((mem_center _ _ _).mp (l m)).1
  have r : (centerMap a ψ U l y).val = t (centerMap a ψ U l x).val :=
    a.equivariant g t h (a.down ψ (Subring.inclusion d x))
      (a.down ψ (Subring.inclusion d y)) (move _ _ e)
  symm
  rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff,U.valuation_lt_one_iff]
  change U.valuation ((centerMap a ψ U l y).val - _) < 1
  rw [r]
  exact small _ (centerMap a ψ U l x).2

end Detectors

end CatLib.Frobenius.External.Companion.Specialization
