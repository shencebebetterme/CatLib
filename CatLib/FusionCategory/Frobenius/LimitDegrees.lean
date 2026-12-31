/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:54:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SegmentParameters
public import CatLib.FusionCategory.Frobenius.FiniteFieldDegree
public import CatLib.FusionCategory.Frobenius.ProcyclicCompanion

/-! # Divisibilities and trace congruences at a fixed point -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Evaluation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Polynomial Filter External.Companion.Affine
variable {U k : Type} [Field k] [Finite k] {u : Ultrafilter U}
local notation "K₀" => AlgebraicClosure k
local notation "Ω" => Germ (u : Filter U) (AlgebraicClosure k)

omit [Finite k] in
theorem constants_mem (A : Subfield Ω) (cl : IsAlgClosed A)
    (m : ∀ z : k, constGerm u (algebraMap k K₀ z) ∈ A) (x : K₀) :
    constGerm u x ∈ A := by
  let i : k →+* A := ((constGerm u).comp (algebraMap k K₀)).codRestrict A m
  let f := minpoly k x
  have ne : f.map i ≠ 0 := (Polynomial.map_ne_zero_iff i.injective).mpr
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral x))
  obtain ⟨z,hz⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot ne (i := A.subtype)
    (x := constGerm u x) (by
      rw [IsRoot,Polynomial.map_map,show A.subtype.comp i =
        (constGerm u).comp (algebraMap k K₀) from rfl,← Polynomial.map_map,eval_map_apply]
      have e : eval x (f.map (algebraMap k K₀)) = 0 := by
        rw [eval_map]; exact minpoly.aeval k x
      rw [e,map_zero])
  exact hz ▸ z.property

theorem divides_eventually (p : ℕ) [Fact p.Prime] [CharP k p]
    (A : Subfield Ω) (m : ∀ z : K₀, constGerm u z ∈ A)
    (d : U → ℕ+) (fix : ∀ x ∈ A,
      lift (fun a => (arithmetic k ^ (d a).val).toRingEquiv.toRingHom) x = x)
    (n : ℕ+) : ∀ᶠ a in (u : Filter U), n.val ∣ (d a).val := by
  let i : Ext k p n →ₐ[k] K₀ := IsAlgClosed.lift
  have h : ∀ᶠ a in (u : Filter U), ∀ x, (arithmetic k ^ (d a).val) (i x) = i x := by
    apply eventually_all.mpr
    intro x
    exact Germ.coe_eq.mp (fix _ (m (i x)))
  filter_upwards [h] with a ha
  rw [← FiniteField.finrank_extension k p n.val]
  exact order_test i ha

open Topology
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : ℂ ≃+* PadicAlgCl ℓ} {g : G}
    {ρ : Representation ℂ G V}

/-- A common multiple forces the trace of the powers of one fixed
unit class to be as close to the rank as prescribed. -/
theorem unit_multiple (h : UnitsAt ι.toRingHom ρ g) {δ : ℝ} (pos : 0 < δ) :
    ∃ m : ℕ+, ∀ j : ℕ, m.val ∣ j →
      dist (ι (character ρ (g^j))) (ι (character ρ 1)) ≤ δ := by
  obtain ⟨τ,c,e⟩ := h.procyclic
  have cont : Continuous (fun a => ι (character τ a)) := c (LinearMap.trace ℂ V)
  obtain ⟨N,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    ((Metric.isOpen_ball (x := ι (character τ 1)) (ε := δ)).preimage cont)
    (Metric.mem_ball_self pos)
  let f := QuotientGroup.mk' N.toSubgroup
  refine ⟨⟨_,orderOf_pos (f frobenius)⟩, fun j hj => ?_⟩
  have mem : frobenius^j ∈ N := (QuotientGroup.eq_one_iff _).mp
    (show f (frobenius^j) = 1 by rw [map_pow]; exact orderOf_dvd_iff_pow_eq_one.mp hj)
  have eq := e (j : ℤ)
  rw [zpow_natCast,zpow_natCast] at eq
  have rank := e 0
  rw [zpow_zero,zpow_zero] at rank
  rw [← eq,← rank]
  exact (Metric.mem_ball.mp (sub mem)).le

end CatLib.Frobenius.External.Companion.Evaluation
