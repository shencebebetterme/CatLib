/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:02:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SliceSemisimple
public import CatLib.FusionCategory.Frobenius.FourMarks

/-! # Removing the central generators of a four-cut subgroup -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Sphere.Four
open Boundary Representation
set_option backward.isDefEq.respectTransparency false

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    {r : ℕ} (f : Ordered r 4 →* G) (P : Subgroup G)

theorem range_le (hf : f (zero r) ∈ P) (hg : f (one r) ∈ P) (x) : f x ∈ P := by
  have hx : x ∈ Subgroup.closure (insert (zero r) (insert (one r) ∅)) := by
    rw [generate]; trivial
  induction hx using Subgroup.closure_induction with
  | mem _ hv =>
    rcases hv with (rfl|rfl|he)
    · exact hf
    · exact hg
    · exact he.elim
  | one => rw [map_one]; exact P.one_mem
  | mul _ _ _ _ hu hv => rw [map_mul]; exact P.mul_mem hu hv
  | inv _ _ hu => rw [map_inv]; exact P.inv_mem hu

theorem commute_all {a : G} (hf : Commute a (f (zero r))) (hg : Commute a (f (one r))) (x) :
    Commute a (f x) := by
  have hx : x ∈ Subgroup.closure (insert (zero r) (insert (one r) ∅)) := by
    rw [generate]; trivial
  induction hx using Subgroup.closure_induction with
  | mem _ hv =>
    rcases hv with (rfl|rfl|he)
    · exact hf
    · exact hg
    · exact he.elim
  | one => rw [map_one]; exact Commute.one_right _
  | mul _ _ _ _ hu hv => rw [map_mul]; exact hu.mul_right hv
  | inv _ _ hu => rw [map_inv]; exact hu.inv_right

theorem semisimple_of_central [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    (ss : IsSemisimpleRepresentation (ρ.comp P.subtype))
    (hf : f (zero r) ∈ P) (hg : f (one r) ∈ P) (U : Set G)
    (gen : P = Subgroup.closure U)
    (central : ∀ a ∈ U, a = f (zero r) ∨ a = f (one r) ∨
      (Commute a (f (zero r)) ∧ Commute a (f (one r)))) :
    IsSemisimpleRepresentation (ρ.comp f) := by
  have factor (a : G) (ha : a ∈ Subgroup.closure U) :
      ∃ x z, a = f x * z ∧ ∀ y, Commute z (f y) := by
    induction ha using Subgroup.closure_induction with
    | mem g hu =>
      rcases central g hu with rfl|rfl|⟨h₀,h₁⟩
      · exact ⟨_,1,(mul_one _).symm,fun _ => Commute.one_left _⟩
      · exact ⟨_,1,(mul_one _).symm,fun _ => Commute.one_left _⟩
      · exact ⟨1,g,by simp,commute_all f h₀ h₁⟩
    | one => exact ⟨1,1,by simp,fun _ => Commute.one_left _⟩
    | mul _ _ _ _ hx hy =>
      obtain ⟨x,z,rfl,hz⟩ := hx
      obtain ⟨y,u,rfl,hu⟩ := hy
      exact ⟨x*y,z*u,by rw [map_mul,(hz y).mul_mul_mul_comm],fun k => (hz k).mul_left (hu k)⟩
    | inv _ _ hx =>
      obtain ⟨x,z,rfl,hz⟩ := hx
      exact ⟨x⁻¹,z⁻¹,by rw [map_inv,mul_inv_rev,(hz x).inv_left.inv_right.eq],
        fun k => (hz k).inv_left⟩
  let i := f.codRestrict P (range_le f P hf hg)
  refine factor_semisimple ss i ?_
  rintro ⟨g,hg'⟩
  obtain ⟨x,z,e,hz⟩ := factor g (gen ▸ hg')
  have h : z ∈ P := by
    rw [e] at hg'
    simpa only [inv_mul_cancel_left] using P.mul_mem (P.inv_mem (range_le f P hf hg x)) hg'
  exact ⟨x,⟨z,h⟩,Subtype.ext e,fun y => Subtype.ext (hz y).eq⟩

end CatLib.Frobenius.Sphere.Four
