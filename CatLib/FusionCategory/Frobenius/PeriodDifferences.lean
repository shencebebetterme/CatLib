/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:32:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PeriodCorrection

/-! # Vectors on which the two endpoint corrections vanish -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open ArtinBraid ColoredBraid groupCohomology Boundary Sphere
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {I : Type} [Fintype I] {J : Type*} [Fintype J] (τ : I ≃ J)
    {n r : ℕ} {w : Fin n → J} {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (Colored r w) V)
    (N : Normalizations τ σ) (b : cocycles₁ (Rep.of σ.dual))

local notation "A" => Rep.of σ.dual
local notation "G" => Colored r w


def differences (X : G) := LinearMap.range (σ X - 1)

variable {τ σ N b} {z v : V} {X Y : Colored r w} {t : ℂ}

omit [Fintype J] in
theorem vanishes_on_differences {U : Module.Dual ℂ V} (hU : σ.dual X U = U)
    (hv : v ∈ differences σ X) : U v = 0 := by
  obtain ⟨x,rfl⟩ := hv
  have e := LinearMap.congr_fun hU (σ X x)
  change U (σ X⁻¹ (σ X x)) = U (σ X x) at e
  rw [Representation.inv_self_apply] at e
  change U (σ X x - x) = 0
  rw [map_sub,e,sub_self]

def stepValue (b : cocycles₁ (Rep.of σ.dual)) (X Y : G) (v : V) : ℂ :=
  primitive b r X v - primitive b r Y v

theorem Reads.step (h : Reads τ σ N b v X Y t) (hr : 0 < r)
    (hx : X^r = 1) (hy : Y^r = 1)
    (vx : v ∈ differences σ X) (vy : v ∈ differences σ Y) :
    t = stepValue b X Y v := by
  obtain ⟨U,B,hU,hB,eq⟩ := h.correction hr hx hy
  rw [eq,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.sub_apply,
    vanishes_on_differences hU vx,vanishes_on_differences hB vy,sub_zero,add_zero]
  rfl

theorem Reads.shift (h : Reads τ σ N b z X Y t) (hr : 0 < r)
    (hx : X^r = 1) (hy : Y^r = 1)
    (vx : v ∈ differences σ X) (vy : v ∈ differences σ Y) :
    Reads τ σ N b (z+v) X Y (t + stepValue b X Y v) := by
  obtain ⟨p,g,hg,hg',rfl⟩ := h
  let f := (N _ _ _ _ p.active).period (restrict b (p.loop τ))
  have hh : Reads τ σ N b v X Y (f (σ g v)) := ⟨p,g,hg,hg',rfl⟩
  refine ⟨p,g,hg,hg',?_⟩
  rw [← hh.step hr hx hy vx vy,map_add,map_add]
  rfl

end CatLib.Frobenius.Disk
