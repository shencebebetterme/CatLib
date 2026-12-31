/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:52:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpecializedTests

/-! # Regularity on the valuation ring of a test curve -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Axis

open Arrangement

variable {J k K E : Type} [Field k] [Field K] [Algebra k K] [Field E]
    {p : ℕ} {z : J → K} {a : (J → Fin p) → K} {U : Finset J}
    {S : Finset (J → Fin p)} {D : Subring K} {L : IntermediateField k K}

open MvPolynomial IntermediateField Filter

variable {b : MvPolynomial J k} {f : PartialMap K E} {G : Filter (PartialMap K E)}

namespace PartialMap

def regular (f : PartialMap K E) (V : ValuationSubring E) : Subring K :=
  (V.toSubring.comap f.hom).map f.dom.subtype

variable {V : ValuationSubring E} {x : K}

theorem mem_regular : x ∈ f.regular V ↔ x ∈ f.dom ∧ f.val x ∈ V := by
  constructor
  · rintro ⟨a,m,rfl⟩
    exact ⟨a.2,(f.on_mem a.2).symm ▸ (show f.hom a ∈ V from m)⟩
  rintro ⟨m,h⟩
  rw [f.on_mem m] at h
  exact ⟨⟨_,m⟩,h,rfl⟩

theorem full_regular (h : Full f.dom) : Full (f.regular V) := by
  have s : f.regular V ≤ f.dom := fun _ m => (mem_regular.mp m).1
  intro x int
  have m := h x (integral_le s int)
  exact mem_regular.mpr ⟨m,f.integral s (fun _ w => (mem_regular.mp w).2) m int⟩

theorem unit_value (hx : x ∈ f.regular V) (hi : x⁻¹ ∈ f.regular V) (ne : x ≠ 0) :
    V.valuation (f.val x) = 1 := by
  obtain ⟨a,u⟩ := mem_regular.mp hx
  obtain ⟨b,v⟩ := mem_regular.mp hi
  refine le_antisymm ((V.valuation_le_one_iff _).mpr u) ?_
  have w := f.mul a b
  rw [mul_inv_cancel₀ ne,f.one] at w
  have t := congrArg V.valuation w
  rw [map_one,map_mul] at t
  exact t.le.trans (mul_le_of_le_one_right zero_le ((V.valuation_le_one_iff _).mpr v))

theorem inverse_regular (u : x ∈ f.dom) (v : x⁻¹ ∈ f.dom) (e : V.valuation (f.val x) = 1) :
    x⁻¹ ∈ f.regular V :=
  mem_regular.mpr ⟨v,by rw [f.inv u v,← V.valuation_le_one_iff,map_inv₀,e,inv_one]⟩

end PartialMap

theorem Generic.inverse {F : Type} [Field F] [Algebra F E] [Algebra k E]
    {V : ValuationSubring E} {m : ℕ} {x : J → k}
    [Finite J] (g : Generic G) (fit : ∀ᶠ f in G, Fits F V m x z D f) (nz : ∀ i, x i ≠ 0) :
    ∀ᶠ f in G, ∀ i, (z i)⁻¹ ∈ f.regular V := by
  apply eventually_all.mpr
  intro i
  filter_upwards [fit,g (z i),g (z i)⁻¹] with f h u v
  exact PartialMap.inverse_regular u v (h.torus _ (nz i))

end Axis

end CatLib.Frobenius.External.Companion.Specialization
