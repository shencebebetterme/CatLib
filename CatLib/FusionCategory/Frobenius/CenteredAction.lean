/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:06:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RationalLineGroups

/-! # Centering a lift by the normalizer of inertia -/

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


variable {σ : RingAut k} {α : RingAut N}
  [Infinite k] [IsAlgClosed N] [Algebra.IsAlgebraic (Base k x) N]

/-- A lift fixing the marked coordinate carries a place over the marked point
to another such place. The geometric group acts transitively on them. -/
theorem Semi.align (a : Semi x α σ) (c : Coord x t)
    (h : constants k U) (m : U.valuation t < 1) :
    ∃ d : Γ k x, ∀ v, d (α v) ∈ U ↔ v ∈ U := by
  let W := U.comap α.symm.toRingHom
  have tW : constants k W := by
    intro v
    change α⁻¹ (algebraMap k N v) ∈ U
    rw [a.inv.base]
    exact h _
  have s : W.valuation t < 1 := by
    rw [show W = U.comap α.symm.toRingHom from rfl,small_preimage,
      show α.symm.toRingHom t = t from c.fixed _ a.inv.on_x]
    exact m
  obtain ⟨d,e⟩ := c.conjugate tW h s m
  refine ⟨d,fun v => (e _).trans ?_⟩
  change α.symm (α v) ∈ U ↔ _
  rw [α.symm_apply_apply]

/-- If conjugating one marked element back into inertia forces the
conjugator to belong to inertia, centering costs nothing in the quotient. -/
theorem Semi.center (a : Semi x α σ) (c : Coord x t)
    (h : constants k U) (m : U.valuation t < 1) (π : Γ k x →* G)
    {s : Γ k x} (u : s ∈ Axis.stabilizing (Base k x) U)
    (test : ∀ d, d * π (a.act s) * d⁻¹ ∈ π '' (Axis.stabilizing (Base k x) U : Set (Γ k x)) →
      d ∈ π '' (Axis.stabilizing (Base k x) U : Set (Γ k x))) :
    ∃ j, π j = 1 ∧ Centered k t (j.toRingEquiv * α) := by
  obtain ⟨d,e⟩ := a.align c h m
  have v : AtCusp U 1 s.toRingEquiv :=
    ⟨u.1,fun z hz => by rw [pow_one]; exact u.2 _ hz⟩
  have r := change_place (d := d.toRingEquiv * α) e v
  have f : (a.left d).act s ∈ Axis.stabilizing (Base k x) U :=
    ⟨r.stable,fun z hz => by simpa only [pow_one] using! r.power _ hz⟩
  obtain ⟨i,hi,b⟩ := test (π d) ⟨_,f,by rw [a.act_left,map_mul,map_mul,map_inv]⟩
  have inv := (Axis.stabilizing (Base k x) U).inv_mem hi
  exact ⟨i⁻¹*d,by rw [map_mul,map_inv,b,inv_mul_cancel],U,h,m,fun z =>
    (inv.1 _).trans (e z)⟩

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
