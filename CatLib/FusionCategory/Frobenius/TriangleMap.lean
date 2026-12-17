/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:20:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TriangleAction

/-! # Mapping out of the ordered four-point sphere group -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Sphere.Four.Triangle
open ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {G : Type*} [Group G] (x y : G)

local notation "S" => reflect (G := G)
local notation "U" => left x y
local notation "V" => right x y

variable {r : ℕ} (hx : x^r = 1) (hy : y^r = 1) (hxy : (x*y)^r = 1)

def sheets (hx : x^r = 1) (hy : y^r = 1) (hxy : (x*y)^r = 1) : Ordered r 4 →* Equiv.Perm (Sheets G) :=
  QuotientGroup.lift _ ((action x y).comp (endpointPerm 4).ker.subtype)
    (lift_condition r _ _ (by
      intro b h
      change action x y (b.val^r) = 1
      rw [map_pow]
      exact disk_power x y hx hy hxy h)
      (fun _ h => kill x y h))

def sheet (g : G) : Sheets G := (true,0,g)
local notation "ρ" => sheets x y hx hy hxy

theorem zero_image (g : G) : ρ (zero r) (sheet g) = sheet (x*g) := by
  change action x y (b^2) (sheet g) = _
  rw [map_pow,middle_image]
  change (true, (0 : Fin 3)-1+1,x*g) = _
  rfl

theorem one_image (g : G) : ρ (one r) (sheet g) = sheet (y*g) := by
  change action x y (a^2) (sheet g) = _
  rw [map_pow,first_image]
  rfl

theorem on_sheet (b : Ordered r 4) : ∃ u : G, ∀ g, ρ b (sheet g) = sheet (u*g) := by
  have h : b ∈ Subgroup.closure (insert (zero r) (insert (one r) ∅)) := by
    rw [generate]; trivial
  induction h using Subgroup.closure_induction with
  | mem _ h =>
    rcases h with (rfl|rfl|he)
    · exact ⟨x,zero_image x y hx hy hxy⟩
    · exact ⟨y,one_image x y hx hy hxy⟩
    · exact he.elim
  | one => exact ⟨1,by simp⟩
  | mul a b _ _ ha hb =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    exact ⟨u*v,fun g => by rw [map_mul,Equiv.Perm.mul_apply,hv,hu,mul_assoc]⟩
  | inv a _ ha =>
    obtain ⟨u,hu⟩ := ha
    refine ⟨u⁻¹,fun g => ?_⟩
    apply (ρ a).injective
    rw [← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one,Equiv.Perm.one_apply,hu,mul_inv_cancel_left]

/-- Left multiplication on a single sheet reads off the required map. -/
def evaluate : Ordered r 4 →* G where
  toFun b := (ρ b (sheet 1)).2.2
  map_one' := by rw [map_one]; rfl
  map_mul' a b := by
    obtain ⟨u,hu⟩ := on_sheet x y hx hy hxy a
    obtain ⟨v,hv⟩ := on_sheet x y hx hy hxy b
    rw [map_mul,Equiv.Perm.mul_apply,hv,hu,hu,mul_one,mul_one]
    rfl

end CatLib.Frobenius.Sphere.Four.Triangle

namespace CatLib.Frobenius.Sphere.Four
open Triangle
variable {G : Type*} [Group G] {r : ℕ}

theorem hom_ext {f g : Ordered r 4 →* G}
    (h₀ : f (zero r) = g (zero r)) (h₁ : f (one r) = g (one r)) : f = g := by
  apply MonoidHom.ext
  intro b
  have h : b ∈ Subgroup.closure (insert (zero r) (insert (one r) ∅)) := by
    rw [generate]; trivial
  induction h using Subgroup.closure_induction with
  | mem _ h =>
    rcases h with (rfl|rfl|he)
    · exact h₀
    · exact h₁
    · exact he.elim
  | one => simp
  | mul _ _ _ _ ha hb => rw [map_mul,map_mul,ha,hb]
  | inv _ _ ha => rw [map_inv,map_inv,ha]

theorem hom_of_triangle (x y : G) (hx : x^r = 1) (hy : y^r = 1) (hxy : (x*y)^r = 1) :
    ∃! f : Ordered r 4 →* G, f (zero r) = x ∧ f (one r) = y := by
  let f := evaluate x y hx hy hxy
  have h₀ : f (zero r) = x := by
    change (sheets x y hx hy hxy (zero r) (sheet 1)).2.2 = _
    rw [zero_image,mul_one]; rfl
  have h₁ : f (one r) = y := by
    change (sheets x y hx hy hxy (one r) (sheet 1)).2.2 = _
    rw [one_image,mul_one]; rfl
  exact ⟨f,⟨h₀,h₁⟩,fun _ h => hom_ext (h.1.trans h₀.symm) (h.2.trans h₁.symm)⟩

end CatLib.Frobenius.Sphere.Four
