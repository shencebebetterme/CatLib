/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:47:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FourFrames
public import CatLib.FusionCategory.Frobenius.FiniteSemisimple
public import Mathlib.Data.ZMod.QuotientGroup

/-! # Semisimplicity is independent of the lifts of the two generators -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Sphere.Four.Frames
open Boundary Representation Subgroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {r : ℕ} {f : Ordered r 4 →* G} {u v : G}
    (h : Frames f u v) (hr : 0 < r) (k : Ordered r 4 →* G)
    (h₀ : k (zero r) = f (zero r) * u) (h₁ : k (one r) = f (one r) * v)

include h h₀ h₁ in
theorem reverse : Frames k u⁻¹ v⁻¹ := by
  have central (y : G) (hu : Commute u y) (hv : Commute v y) (hy : ∀ x, Commute (f x) y)
      (x : Ordered r 4) : Commute (k x) y⁻¹ := by
    apply Commute.inv_right
    have hx : x ∈ Subgroup.closure (insert (zero r) (insert (one r) ∅)) := by
      rw [generate]; trivial
    induction hx using Subgroup.closure_induction with
    | mem _ hv' =>
      rcases hv' with (rfl|rfl|he)
      · rw [h₀]; exact (hy _).mul_left hu
      · rw [h₁]; exact (hy _).mul_left hv
      · exact he.elim
    | one => rw [map_one]; exact Commute.one_left _
    | mul _ _ _ _ hu hv => rw [map_mul]; exact hu.mul_left hv
    | inv _ _ hu => rw [map_inv]; exact hu.inv_left
  exact ⟨by rw [inv_pow,h.left,inv_one],by rw [inv_pow,h.right,inv_one],
    h.commute.inv_left.inv_right,central _ (Commute.refl _) h.commute.symm h.fst,
    central _ h.commute (Commute.refl _) h.snd⟩

include h hr h₀ h₁ in
theorem semisimple (ρ : Representation ℂ G V)
    (ss : IsSemisimpleRepresentation (ρ.comp f)) : IsSemisimpleRepresentation (ρ.comp k) := by
  let U := zpowers u
  let W := zpowers v
  let : Finite U := finite_zpowers.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨r,hr,h.left⟩)
  let : Finite W := finite_zpowers.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨r,hr,h.right⟩)
  let : CommGroup U := { (inferInstance : Group U) with mul_comm := mul_comm' }
  let : CommGroup W := { (inferInstance : Group W) with mul_comm := mul_comm' }
  let a : U × W := (⟨u,mem_zpowers u⟩,1)
  let d : U × W := (1,⟨v,mem_zpowers v⟩)
  have ha : a ^ r = 1 := Prod.ext (Subtype.ext h.left) (one_pow r)
  have hd : d ^ r = 1 := Prod.ext (one_pow r) (Subtype.ext h.right)
  obtain ⟨χ,hχ,tχ⟩ := (triangle_iff r a d).mpr
    ⟨ha,hd,by rw [mul_pow,ha,hd,mul_one]⟩
  have comm (x : U) (y : W) : Commute x.val y.val := by
    obtain ⟨i,hi⟩ := mem_zpowers_iff.mp x.property
    obtain ⟨j,hj⟩ := mem_zpowers_iff.mp y.property
    rw [← hi,← hj]
    exact (h.commute.zpow_left i).zpow_right j
  let t := U.subtype.noncommCoprod W.subtype comm
  have fixed (g : Ordered r 4) (p : U × W) : Commute (f g) (t p) := by
    obtain ⟨i,hi⟩ := mem_zpowers_iff.mp p.1.property
    obtain ⟨j,hj⟩ := mem_zpowers_iff.mp p.2.property
    change Commute (f g) (p.1.val * p.2.val)
    rw [← hi,← hj]
    exact ((h.fst g).zpow_right i).mul_right ((h.snd g).zpow_right j)
  let m := f.noncommCoprod t fixed
  have left : m.comp (MonoidHom.inl _ _) = f := MonoidHom.noncommCoprod_comp_inl _ _ _
  have eq : m.comp ((MonoidHom.id _).prod χ) = k := by
    apply hom_ext
    · change f (zero r) * t (χ (zero r)) = _
      rw [hχ,h₀]
      change f (zero r) * (u * 1) = _
      rw [mul_one]
    · change f (one r) * t (χ (one r)) = _
      rw [tχ,h₁]
      change f (one r) * (1 * v) = _
      rw [one_mul]
  rw [← eq]
  refine graph_semisimple (H := Ordered r 4) (J := U × W) (ρ.comp m) χ ?_
  change IsSemisimpleRepresentation (ρ.comp (m.comp (MonoidHom.inl _ _)))
  rwa [left]

include h hr h₀ h₁ in
theorem semisimple_iff (ρ : Representation ℂ G V) :
    IsSemisimpleRepresentation (ρ.comp k) ↔ IsSemisimpleRepresentation (ρ.comp f) :=
  ⟨(h.reverse k h₀ h₁).semisimple hr f (by rw [h₀,mul_inv_cancel_right])
    (by rw [h₁,mul_inv_cancel_right]) ρ,h.semisimple hr k h₀ h₁ ρ⟩

end CatLib.Frobenius.Sphere.Four.Frames
