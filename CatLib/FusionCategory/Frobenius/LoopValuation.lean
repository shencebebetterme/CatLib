/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:56:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LoopResidues
public import CatLib.FusionCategory.Frobenius.FixedExtensions

/-! # Valuations from limits of complex loops -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed.Loops

open Filter Topology Shrinking
open scoped unitInterval
variable {α β : Type} {v : Filter α} {u : Ultrafilter β}
variable {G N : Type} [Group G] [Field N] {ρ : G →* RingAut N}
    {U : Ultrafilter α} {W : ValuationSubring N}
    {φ : N →+* Samples (U : Filter α) u} {x : N}

variable (φ) in
def ring := (often (U : Filter α) (Limits u)).comap φ

structure Centered (φ : N →+* Samples (U : Filter α) u) (W : ValuationSubring N) : Prop where
  mem : ∀ x ∈ ring φ, x ∈ W
  small : ∀ x, Vanishes (φ x) → W.valuation x < 1

theorem center (φ : N →+* Samples (U : Filter α) u) : ∃ W, Centered φ W := by
  let ideal : Ideal (ring φ) :=
    { carrier := {x | Vanishes (φ x)}
      zero_mem' := by simp only [Set.mem_ofPred_eq,Subring.coe_zero,map_zero]; exact Vanishes.zero
      add_mem' := by
        intro x y h t
        rw [Set.mem_ofPred_eq,Subring.coe_add,map_add]
        exact Vanishes.add h t
      smul_mem' := by
        intro x y h
        rw [Set.mem_ofPred_eq,smul_eq_mul,Subring.coe_mul,map_mul]
        exact Vanishes.mul h x.2 }
  have ne : ideal ≠ ⊤ := by
    intro eq
    have t : (1:ring φ) ∈ ideal := eq.symm ▸ Submodule.mem_top
    have e : Vanishes (φ (1:N)) := t
    rw [map_one] at e
    exact Leading.one.exclusive e
  obtain ⟨W,h,m⟩ := Ideal.image_subset_nonunits_valuationSubring ideal ne
  refine ⟨W,fun _ a => h a,fun x z => W.mem_nonunits_iff.mp ?_⟩
  have q : x ∈ ring φ := by
    change φ x ∈ often _ _
    generalize φ x = y at z ⊢
    obtain ⟨f,rfl⟩ := germ_surj _ y
    exact (often_mem _).mpr ((Germ.liftPred_coe.mp z).mono fun _ w => limits_iff.mpr ⟨0,w⟩)
  exact m ⟨⟨x,q⟩,z,rfl⟩

theorem ring_closed (φ : N →+* Samples (U : Filter α) u) : Closed (ring φ) := by
  intro x h
  let q := (φ.comp (ring φ).subtype).codRestrict (often _ (Limits u)) (fun a => a.property)
  exact samples_closed _ (RingHom.IsIntegralElem.of_comp (f := q) (g := (often _ (Limits u)).subtype)
    ((show (ring φ).subtype.IsIntegralElem x from h).map φ))

namespace Centered
variable (h : Centered φ W)
include h

theorem leading (v : W.valuation x = 1) (m : x ∈ ring φ) : Leading (φ x) :=
  (Loops.split m).resolve_left (fun a => (h.small x a).ne v)

theorem value_one (m : Leading (φ x)) : W.valuation x = 1 := by
  have nx : x ≠ 0 := fun t => m.unit.ne_zero (by rw [t,map_zero])
  have t : Leading (φ x⁻¹) := Leading.one.divide m (by rw [← map_mul,inv_mul_cancel₀ nx,map_one])
  have le := (W.valuation_le_one_iff _).mpr (h.mem _ t.mem)
  rw [map_inv₀,inv_le_one₀ (W.valuation.pos_iff.mpr nx)] at le
  exact le_antisymm ((W.valuation_le_one_iff _).mpr (h.mem _ m.mem)) le

variable [Finite G] (s : ManyUnits ρ W)
    (base : ∀ a ∈ invariants ρ, a ∈ W → a ∈ ring φ)
include base

omit h in
theorem bounded_mem : bounded ρ W ≤ ring φ := by
  have fin : Finite (bounded_stable (ρ := ρ) (W := W)).action.range :=
    Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective _)
  let A := bounded ρ W ⊓ invariants ρ
  have le : A ≤ ring φ := fun a m => base _ m.2 (bounded_le m.1)
  intro a ha
  have b : A.subtype.IsIntegralElem a :=
    bounded_stable.integral inf_le_left rfl ha
  exact ring_closed _ _ (RingHom.IsIntegralElem.of_comp (f := Subring.inclusion le)
    (g := (ring φ).subtype) b)

include s in
theorem units (v : W.valuation x = 1) : Leading (φ x) := by
  obtain ⟨c,hc,u,t⟩ := s.shift x
  have eq : W.valuation (x+c) = 1 :=
    le_antisymm (by simpa [v,u] using W.valuation.map_add x c) (by simpa using t 1)
  have r : (x+c)⁻¹ ∈ bounded ρ W := bounded_iff.mpr fun g => by
    rw [map_inv₀,map_add,hc g,← W.valuation_le_one_iff,map_inv₀]
    exact inv_le_one_of_one_le₀ (t g)
  have r' : x / (x+c) ∈ bounded ρ W := bounded_iff.mpr fun g => by
    rw [map_div₀,map_add,hc g]
    exact (W.valuation_le_one_iff _).mp (shifted (t g) u)
  exact (h.leading (by rw [map_div₀,v,eq,div_one]) (bounded_mem base r')).divide
    (h.leading (by rw [map_inv₀,eq,inv_one]) (bounded_mem base r))
    (by rw [div_eq_mul_inv,map_mul])

end Centered

end Mixed.Loops

end CatLib.Frobenius.External.Companion.Specialization
