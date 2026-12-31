/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:41:22 +08:00
-/
module

public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Compact
public import Mathlib.GroupTheory.Index

/-! # A quotient of an open subgroup trivial on the lifts of a chosen generator. -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Pencil
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F G : Type} [Group F] [TopologicalSpace F] [Group G] [TopologicalSpace G]
    {x : F}


/-- The marked cusp has trivial inertia on the target. The open
subgroup need not be normal. -/
structure Chart (x : F) (G : Type) [Group G] [TopologicalSpace G] where
  sheet : Subgroup F
  index : sheet.FiniteIndex
  op : IsOpen (sheet : Set F)
  map : sheet →ₜ* G
  onto : Surjective map
  kill : ∀ (h : sheet) (c : F) (k : ℕ), h.val = c * x ^ k * c⁻¹ → map h = 1

attribute [instance] Chart.index

namespace Chart
variable (D : Chart x G)

/-- Both identifications of the base point may change. -/
def Compatible (α : F →* F) (σ : G →* G) : Prop :=
  ∃ (u : F) (v : G), ∀ h : D.sheet, ∃ k : D.sheet,
    k.val = u * α h.val * u⁻¹ ∧ D.map k = v * σ (D.map h) * v⁻¹

variable {L : Type} [Group L] [TopologicalSpace L] (i : L →ₜ* F) (q : L →ₜ* G)

theorem finite_index {B : Type} [Finite B] (a : F → B)
    (e : ∀ g h : F, a g = a h → ∃ l : L, i l = g⁻¹ * h) :
    i.toMonoidHom.range.FiniteIndex := by
  have : Finite (F ⧸ i.toMonoidHom.range) :=
    Finite.of_injective (fun z => a z.out) fun z w h => by
      rw [← z.out_eq',← w.out_eq']
      exact QuotientGroup.eq.mpr (e _ _ h)
  exact Subgroup.finiteIndex_of_finite_quotient

variable [T2Space F] [CompactSpace L]

def rangeEquiv (a : Injective i) : L ≃ₜ* i.toMonoidHom.range := by
  let e := MulEquiv.ofBijective i.toMonoidHom.rangeRestrict
    ⟨fun l t eq => a (congrArg Subtype.val eq),i.toMonoidHom.rangeRestrict_surjective⟩
  have c : Continuous e.toEquiv := i.continuous.subtype_mk _
  exact ⟨e,c,c.homeoOfEquivCompactToT2.symm.continuous⟩

theorem of_cover [IsTopologicalGroup F] (a : Injective i) (b : Surjective q)
    (fin : i.toMonoidHom.range.FiniteIndex)
    (k : ∀ g c (j : ℕ), i g = c * x ^ j * c⁻¹ → q g = 1) :
    ∃ D : Chart x G, ∀ (α : F →* F) (σ : G →* G) (u : F) (v : G),
      (∀ p, ∃ p', i p' = u * α (i p) * u⁻¹ ∧ q p' = v * σ (q p) * v⁻¹) →
        D.Compatible α σ := by
  let e := rangeEquiv i a
  let r := q.comp (⟨e.symm.toMulEquiv.toMonoidHom,e.symm.continuous⟩ :
    i.toMonoidHom.range →ₜ* L)
  have id (p) : r (e p) = q p := congrArg q (e.symm_apply_apply p)
  have ker (h : i.toMonoidHom.range) (c : F) (j : ℕ)
      (w : h.val = c * x ^ j * c⁻¹) : r h = 1 := by
    obtain ⟨l,rfl⟩ := e.surjective h
    rw [id]
    exact k _ _ _ w
  refine ⟨⟨_,fin,Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (isCompact_range i.continuous).isClosed,r,b.comp e.symm.surjective,ker⟩,?_⟩
  intro α σ u v h
  refine ⟨u,v,?_⟩
  change ∀ l : i.toMonoidHom.range, ∃ t : i.toMonoidHom.range, _ ∧ r t = v * σ (r l) * v⁻¹
  intro l
  obtain ⟨w,rfl⟩ := e.surjective l
  obtain ⟨t,ht,dt⟩ := h w
  exact ⟨e t,ht,by rw [id,id,dt]⟩

end Chart

end CatLib.Frobenius.Pencil
