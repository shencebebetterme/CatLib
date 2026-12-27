/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:15:03 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Connected.Component

/-! # Finite semisimplicity and connectedness of a component

The condensing object need not be simple for completeness, finiteness
or decomposition. When it is simple, all simple condensates lie in
one component in the sense of Douglas–Reutter §1.2, and the inclusion
is a biequivalence precisely when the whole bicategory is connected.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory Limits
set_option backward.isDefEq.respectTransparency false
universe w v u
variable {B : Type u} [Bicategory.{w,v} B] {G X Y : B}
    [∀ X Y : B, Abelian (X ⟶ Y)]

/-- If the target is simple, the forward leg cannot vanish. -/
theorem Condensation.linked [LocallyAdditive B] [SimpleObject X] (c : Condensation G X) :
    Linked G X := by
  refine ⟨c.f, fun hz => Simple.not_isZero (𝟙 X) ?_⟩
  exact IsZero.of_epi c.retraction.r ((precomp X c.g).map_isZero hz)

variable (k : Type*) [Field k] [∀ X Y : B, Linear k (X ⟶ Y)]

section Local
variable [LocallyFiniteSemisimple k B] [HasAdjoints B]
include k

/-- The simple objects in the component are precisely the simple
targets reachable by nonzero arrows. -/
theorem condenses_iff_linked [SimpleObject X] :
    Nonempty (Condensation G X) ↔ Linked G X :=
  ⟨fun c => c.some.linked, fun p => p.condenses k⟩

/-- Any linked simple basepoints determine the same object class. -/
theorem Linked.same_component [SimpleObject G] [SimpleObject X] (h : Linked G X) (Y : B) :
    Nonempty (Condensation G Y) ↔ Nonempty (Condensation X Y) :=
  ⟨fun c => ⟨(h.symm.condenses k).some.comp c.some⟩,
    fun c => ⟨(h.condenses k).some.comp c.some⟩⟩

/-- Any two simple objects in this component are linked through its basepoint. -/
theorem Component.connected (G : B) [SimpleObject G] : Connected (Component G) := by
  intro X Y sx sy
  let : SimpleObject X.obj := sx
  let : SimpleObject Y.obj := sy
  exact show Linked X.obj Y.obj from Linked.trans k
    X.condenses.some.linked.symm Y.condenses.some.linked

end Local

namespace Component

/-- Every summand of a condensate is another condensate, giving the
component its own decomposition into simple objects. -/
theorem decompositions (h : HasSimpleDecompositions B) :
    HasSimpleDecompositions (Component G) := by
  intro X
  obtain ⟨n, D, hs, ⟨q⟩⟩ := h X.obj
  let d (i : Fin n) : Condensation X.obj (D i) :=
    ⟨q.π i, q.ι₀ i, Retract.ofIso (q.diagonal i).symm⟩
  let E (i : Fin n) := X.target (d i)
  exact ⟨n, E, hs, ⟨liftSum (D := E) (P := X) q⟩⟩

/-- Filter a finite list of representatives by the existence of a
condensation from `G`. -/
theorem finiteSimples (h : FiniteSimpleObjects B) : FiniteSimpleObjects (Component G) := by
  classical
  obtain ⟨n,D,hs,covers⟩ := h
  let S := {i : Fin n // Nonempty (Condensation G (D i))}
  let e := (Fintype.equivFin S).symm
  let E (j : S) : Component G := ⟨D j.val, j.property⟩
  refine ⟨_, fun i => E (e i), fun i => hs (e i).val, ?_⟩
  intro Y hY
  obtain ⟨i, ⟨a⟩⟩ := covers Y.obj hY
  let j : S := ⟨i, ⟨Y.condenses.some.comp (Condensation.ofEquivalence (reverse a))⟩⟩
  refine ⟨e.symm j, ?_⟩
  dsimp only
  rw [e.apply_symm_apply]
  exact ⟨liftEquivalence a⟩

instance [FiniteSemisimple k B] : FiniteSemisimple k (Component G) where
  complete := ⟨sums (FiniteSemisimple.complete (k := k)).1,
    complete (FiniteSemisimple.complete (k := k)).2⟩
  decomposition := decompositions (FinitePresemisimple.decomposition (k := k))
  finiteSimples := finiteSimples (FinitePresemisimple.finiteSimples (k := k))

end Component

variable [FiniteSemisimple k B]
include k

/-- Membership is detected on simple targets of nonzero arrows.
This also identifies the component of the zero object. -/
theorem condenses_iff_support :
    Nonempty (Condensation G X) ↔ ∀ Y : B, SimpleObject Y → Linked X Y → Linked G Y := by
  constructor
  · intro c Y s p
    exact (c.some.comp (p.condenses k).some).linked
  intro h
  obtain ⟨n, D, hs, ⟨q⟩⟩ := FinitePresemisimple.decomposition (k := k) X
  let d (i : Fin n) : Condensation X (D i) :=
    ⟨q.π i, q.ι₀ i, Retract.ofIso (q.diagonal i).symm⟩
  let E (i : Fin n) : Component G := by
    let := hs i
    exact ⟨D i, (h (D i) (hs i) (d i).linked).condenses k⟩
  exact ⟨Component.sumCondensation E q⟩

/-- In a connected finite semisimple bicategory every object is
a single 2-condensate of any simple object. -/
theorem Connected.condenses (h : Connected B) (G : B) [s : SimpleObject G] (X : B) :
    Nonempty (Condensation G X) :=
  (condenses_iff_support k).mpr fun Y t _ => h G Y s t

/-- Linkage of the simple objects is equivalent to generation by
condensations of any fixed simple object. -/
theorem connected_iff_condenses (G : B) [SimpleObject G] :
    Connected B ↔ ∀ X, Nonempty (Condensation G X) := by
  refine ⟨fun h => h.condenses k G, ?_⟩
  intro c X Y s t
  exact Linked.trans k (c X).some.linked.symm (c Y).some.linked

/-- The inclusion of the component based at a simple object is a
biequivalence exactly in the connected case. -/
theorem Component.inclusion_iff (G : B) [SimpleObject G] :
    IsBiequivalence (inclusion G).toPseudofunctor ↔ Connected B := by
  rw [connected_iff_condenses k G]
  constructor
  · intro h X
    obtain ⟨U,⟨e⟩⟩ := h.onObjects X
    exact ⟨U.condenses.some.comp (Condensation.ofEquivalence e)⟩
  · intro h
    exact ⟨fun X Y => inferInstanceAs (𝟭 (X.obj ⟶ Y.obj)).IsEquivalence,
      fun X => ⟨⟨X,h X⟩,⟨Bicategory.Equivalence.id X⟩⟩⟩

end CatLib.TwoCategory
