/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:57:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedAutomorphisms

/-! # Restricting a semilinear action to every fully invariant slice -/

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

variable {P : ProfiniteGrp.{0}} {p : ℕ} {π : Γ k x →* P}
  {H C : OpenNormalSubgroup P}
variable {σ : RingAut k} {α : RingAut N}
variable [IsGalois (Base k x) N]
    (D : Slice π C) (twr : Tower p π) (s : Stage p N H C m)

namespace Slice

include twr s in
theorem invariant (a : Semi x α σ) (v : N) (h : v ∈ D.L) : α v ∈ D.L := by
  obtain ⟨b,c,e⟩ := induced twr.continuous twr.surj twr.tame twr.away a.inv.act
    a.inv.continuous a.inv.outside_act
  apply (D.mem _).mpr
  intro g m
  have j : π (a.inv.act g) ∈ C := by
    rw [← e]
    exact s.stable _ c _ ((cut_eq _).mp m)
  have u : α.symm (g (α v)) = v := (D.mem _).mp h _ ((cut_eq _).mpr j)
  exact α.symm_apply_eq.mp u

def restrict (a : Semi x α σ) : RingAut D.L where
  toFun y := ⟨α y.val,D.invariant twr s a _ y.2⟩
  invFun y := ⟨α⁻¹ y.val,D.invariant twr s a.inv _ y.2⟩
  left_inv y := Subtype.ext (α.symm_apply_apply y.val)
  right_inv y := Subtype.ext (α.apply_symm_apply y.val)
  map_mul' _ _ := Subtype.ext (map_mul α _ _)
  map_add' _ _ := Subtype.ext (map_add α _ _)

theorem restrict_apply (a : Semi x α σ) (v : D.L) :
    D.i (D.restrict twr s a v) = α (D.i v) := rfl

theorem restrict_left (a : Semi x α σ) (g : Γ k x) :
    D.restrict twr s (a.left g) = D.τ (D.π g) * D.restrict twr s a := by
  apply RingEquiv.ext
  intro u
  apply D.i.injective
  rw [RingAut.mul_apply,D.action_eq,restrict_apply,restrict_apply]
  rfl

theorem restrict_conj (a : Semi x α σ) (g : Γ k x) :
    D.τ (D.π (a.act g)) =
    D.restrict twr s a * D.τ (D.π g) * (D.restrict twr s a)⁻¹ := by
  apply RingEquiv.ext
  intro u
  apply D.i.injective
  rw [RingAut.mul_apply,RingAut.mul_apply,restrict_apply,D.action_eq,D.action_eq]
  rfl

theorem acts {r : V →+* V} {q : ℕ} (a : Semi x α σ) (e : Acts x α r q) :
    Acts D.X (D.restrict twr s a) r q :=
  ⟨Subtype.ext a.on_x,fun y => Subtype.ext (e.onScalars y),e.positive,e.reduces⟩

end Slice

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
