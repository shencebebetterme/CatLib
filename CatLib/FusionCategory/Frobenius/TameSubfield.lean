/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:39:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TameOrbitSum

/-! # Valuation grid in the subfield fixed by powers of inertia -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Axis

open IsLocalRing

variable {F E : Type} [Field F] [Field E] [Algebra F E] {V : ValuationSubring E}
    {p m : ℕ} {x t : E}

/-- Orders on the unramified subfield are integers. -/
def IntegralOrders (F : Type) [Field F] [Algebra F E] (V : ValuationSubring E) (t : E) : Prop :=
  ∀ x : E, IsSeparable F x → (∀ g : stabilizing F V, g.val x = x) → Value V t 1 x

def tame (F : Type) [Field F] [Algebra F E] (V : ValuationSubring E) (m : ℕ) :
    IntermediateField F E :=
  separableClosure F E ⊓ IntermediateField.fixedField
    (Subgroup.closure (Set.range (fun g : stabilizing F V => (g.val ^ m))))

theorem mem_tame : x ∈ tame F V m ↔ IsSeparable F x ∧
    ∀ g : stabilizing F V, (g.val^m) x = x := by
  change x ∈ separableClosure F E ∧ x ∈ IntermediateField.fixedField
    (Subgroup.closure (Set.range (fun g : stabilizing F V => (g.val ^ m)))) ↔ _
  rw [mem_separableClosure_iff,IntermediateField.mem_fixedField_iff]
  constructor
  · exact fun h => ⟨h.1,fun g => h.2 _ (Subgroup.subset_closure (Set.mem_range_self g))⟩
  rintro ⟨s,r⟩
  have sub : Subgroup.closure (Set.range (fun g : stabilizing F V => (g.val ^ m))) ≤
      MulAction.stabilizer (Gal(E/F)) x :=
    (Subgroup.closure_le _).mpr (by rintro _ ⟨g,rfl⟩; exact r g)
  exact ⟨s,fun g hg => sub hg⟩

theorem IntegralOrders.tame_value [Fact p.Prime] [CharP E p]
    (h : IntegralOrders F V t) (cop : p.Coprime m) (pos : 0 < m) (a : x ∈ tame F V m) :
    Value V t m x := by
  intro nz
  obtain ⟨s,f⟩ := mem_tame.mp a
  obtain ⟨y,sy,fy,e⟩ := orbit_sum cop pos nz s f
  have ne : y ≠ 0 := by
    intro r
    exact pow_ne_zero _ (V.valuation.pos_iff.mpr nz).ne' (e.symm.trans (r ▸ map_zero _))
  simpa only [pow_one,e] using h y sy fy ne

theorem IntegralOrders.root_value [Fact p.Prime] [CharP E p]
    (h : IntegralOrders F V t) (cop : p.Coprime m) (pos : 0 < m)
    {u : E} (e : u^m = t) (a : x ∈ tame F V m) : Value V u 1 x := by
  intro nz
  obtain ⟨q,hq⟩ := h.tame_value cop pos a nz
  refine ⟨q,?_⟩
  rw [pow_one]
  apply (pow_left_inj₀ zero_le zero_le pos.ne').mp
  rw [hq,← e,map_pow,← zpow_natCast,← zpow_mul,mul_comm, zpow_mul,zpow_natCast]

end Axis

end CatLib.Frobenius.External.Companion.Specialization
