/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:27:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.VerticalLifts

/-! # The intermediate field belonging to a finite quotient -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

open Arrangement MvPolynomial
variable {J k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W : ValuationSubring N} {z : J → N} {ρ : G →* RingAut N}
variable {b : MvPolynomial J V} {D : Subring N} {x : N}

open IsLocalRing

variable {Q : Type} [Group Q] {d : G →* Q}

/-- The intermediate field fixed by the kernel of a specified map. -/
structure Subcover (k : Type) [Field k] [Algebra k N]
    (ρ : G →* RingAut N) (d : G →* Q) where
  L : IntermediateField k N
  mem : ∀ x, x ∈ L ↔ ∀ g, d g = 1 → ρ g x = x
  act : G →* RingAut L
  move : ∀ g x, (act g x).val = ρ g x.val

theorem subcover (c : ∀ a : k, algebraMap k N a ∈ invariants ρ) (d : G →* Q) :
    Nonempty (Subcover k ρ d) := by
  let L : IntermediateField k N := {
    carrier := {x | ∀ g, d g = 1 → ρ g x = x}
    add_mem' := fun h t g m => by rw [map_add,h g m,t g m]
    mul_mem' := fun h t g m => by rw [map_mul,h g m,t g m]
    one_mem' := fun g _ => map_one _
    zero_mem' := fun g _ => map_zero _
    inv_mem' := fun _ h g m => by rw [map_inv₀,h g m]
    algebraMap_mem' := fun a g _ => c a g }
  have s : Stable ρ L.toSubring := by
    intro g x h u m
    have eq : d (g⁻¹*u*g) = 1 := by rw [map_mul,map_mul,map_inv,m,mul_one,inv_mul_cancel]
    have r := congrArg (ρ g) (h _ eq)
    rwa [← RingAut.mul_apply,← map_mul,← mul_assoc,mul_inv_cancel_left,map_mul,
      RingAut.mul_apply] at r
  exact ⟨L,fun _ => Iff.rfl,s.action,fun _ _ => rfl⟩

namespace Subcover
variable (C : Subcover k ρ d)

def i : C.L →+* N := C.L.val.toRingHom

def π : G →* C.act.range := C.act.rangeRestrict

def τ : C.act.range →* RingAut C.L := C.act.range.subtype

instance [Finite G] : Finite C.act.range := Finite.of_surjective _ C.act.rangeRestrict_surjective

theorem action (g : G) (u) : C.i (C.τ (C.π g) u) = ρ g (C.i u) := C.move g u

theorem invariant (a : x ∈ invariants ρ) : x ∈ C.L := (C.mem x).mpr fun g _ => a g

theorem galois {v : J → C.L} (gal : Over ρ (fixedField k z)) (eq : ∀ i, C.i (v i) = z i) :
    Over C.τ (fixedField k v) := by
  have e : C.L.val '' range v = range z := by rw [← Set.range_comp,show C.L.val ∘ v = z from funext eq]
  have a : (fixedField k v).map C.L.val = fixedField k z := by
    rw [fixedField,IntermediateField.adjoin_map,e]
  refine ⟨Subtype.val_injective,fun u => ⟨fun h => ?_,fun m g => ?_⟩⟩
  · have r : C.i u ∈ fixedField k z := (gal.fixed _).mp (fun g =>
      (C.action g u).symm.trans (congrArg C.i (h (C.π g))))
    rw [← a] at r
    obtain ⟨b,m,e⟩ := r
    exact (C.i.injective e) ▸ m
  obtain ⟨g,rfl⟩ := C.act.rangeRestrict_surjective g
  apply C.i.injective
  exact (C.action _ _).trans ((gal.fixed _).mpr (a ▸ (show C.i u ∈ (fixedField k v).map C.L.val
    from ⟨u,m,rfl⟩)) g)

end Subcover

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
