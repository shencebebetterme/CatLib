/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:44:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GaussFractions
public import Mathlib.FieldTheory.Galois.IsGaloisGroup

/-! # Fixed fields for finite groups and intermediate parameter fields -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

open IntermediateField
variable {G N k : Type} [Group G] [Field N] [Field k] [Algebra k N]
    {ρ : G →* RingAut N} {F E : IntermediateField k N}

structure Over (ρ : G →* RingAut N) (F : IntermediateField k N) : Prop where
  faithful : Injective ρ
  fixed : ∀ x : N, x ∈ invariants ρ ↔ x ∈ F

namespace Over

variable (h : Over ρ F)
include h

theorem constants (a : k) : algebraMap k N a ∈ invariants ρ :=
  (h.fixed _).mpr (F.algebraMap_mem a)

theorem galois :
    let _ := MulSemiringAction.compHom N ρ
    IsGaloisGroup G F N := by
  let _ := MulSemiringAction.compHom N ρ
  constructor
  · exact ⟨fun e => h.faithful (RingEquiv.ext fun x => e x)⟩
  · constructor
    intro g a x
    change ρ g (a.val * x) = a.val * ρ g x
    rw [map_mul,(h.fixed _).mpr a.2 g]
  exact ⟨fun x m => ⟨⟨x,(h.fixed _).mp m⟩,rfl⟩⟩

variable [Finite G]

theorem finite : FiniteDimensional F N :=
  let _ := MulSemiringAction.compHom N ρ
  have := h.galois
  IsGaloisGroup.finiteDimensional G F N

theorem algebraic : Algebra.IsAlgebraic F N := by
  have := h.finite
  exact Algebra.IsAlgebraic.of_finite F N

theorem over (inc : F ≤ E) (H : Subgroup G)
    (mem : ∀ g, g ∈ H ↔ ∀ x ∈ E, ρ g x = x) : Over (ρ.comp H.subtype) E := by
  let _ := MulSemiringAction.compHom N ρ
  have := h.galois
  let E' := F.extendScalars inc
  have eq : H = fixingSubgroup G (E' : Set N) := by
    ext g
    rw [mem]
    exact (mem_fixingSubgroup_iff G).symm
  refine ⟨h.faithful.comp Subtype.val_injective,fun x => ⟨fun hx => ?_,fun hx g => (mem _).mp g.2 _ hx⟩⟩
  have v : ∀ g : H, g • x = x := hx
  rw [eq] at v
  obtain ⟨u,eu⟩ := Algebra.IsInvariant.isInvariant (A := E') x v
  exact eu ▸ u.2

theorem extension (g : Gal(N/F)) : ∃ a, ∀ x, ρ a x = g x := by
  let _ := MulSemiringAction.compHom N ρ
  have := h.galois
  obtain ⟨a,rfl⟩ := (IsGaloisGroup.mulEquivAlgEquiv G F N).surjective g
  exact ⟨a,fun _ => rfl⟩

end Over

variable {J : Type} {z : J → N}

theorem fixed_vars {g : RingAut N} (c : ∀ a : k, g (algebraMap k N a) = algebraMap k N a)
    (m : ∀ i, g (z i) = z i) {x : N} (hx : x ∈ adjoin k (range z)) : g x = x := by
  induction hx using adjoin_induction with
  | mem a v => obtain ⟨i,rfl⟩ := v; exact m i
  | algebraMap a => exact c a
  | add a b _ _ e f => rw [map_add,e,f]
  | inv a _ e => rw [map_inv₀,e]
  | mul a b _ _ e f => rw [map_mul,e,f]

def keeps (ρ : G →* RingAut N) (z : J → N) : Subgroup G where
  carrier := {g | ∀ i, ρ g (z i) = z i}
  one_mem' := by simp
  mul_mem' {g h} a b i := by rw [map_mul,RingAut.mul_apply,b,a]
  inv_mem' {g} a i := by rw [map_inv,← a i]; exact (ρ g).symm_apply_apply _ |>.trans (a i).symm

theorem Over.parameters [Finite G] (h : Over ρ F) (inc : F ≤ adjoin k (range z)) :
    Over (ρ.comp (keeps ρ z).subtype) (adjoin k (range z)) :=
  h.over inc _ (fun g => ⟨fun t _ m => fixed_vars (fun c => h.constants c g) t m,
    fun t i => t _ (subset_adjoin k _ (mem_range_self i))⟩)

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
