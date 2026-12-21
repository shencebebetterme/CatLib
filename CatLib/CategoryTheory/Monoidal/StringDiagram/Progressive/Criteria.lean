/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:28:14 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Progressive.Sweep

/-! # Invariance of arbitrary progressive diagrams without a supplied contraction -/
@[expose] public section
noncomputable section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory Category Boundary
set_option backward.isDefEq.respectTransparency false
universe u
variable {I : Type u}
variable {a b x y z w : Boundary I}

namespace Block
variable {s t : Diagram I a b}

theorem match_label (e : mk s = mk t) {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [MonoidalCategory C] [MonoidalCategory D] (c : I → C) (F : C ⥤ D)
    [F.LaxMonoidal] [F.OplaxMonoidal] (u : s.Label c) :
    ∃ v : t.Label c, s.value c u = t.value c v ∧
      s.value (F.obj ∘ c) (s.transport c F u) = t.value (F.obj ∘ c) (t.transport c F v) := by
  obtain ⟨p,q,H⟩ := exact_mk e
  obtain ⟨E,h⟩ := H c F
  refine ⟨E u,?_⟩
  have k := h u
  rw [Move.unique c p (.refl _),Move.unique c q (.refl _),
    Move.unique (F.obj ∘ c) p (.refl _),Move.unique (F.obj ∘ c) q (.refl _)] at k
  simpa only [Move.iso,Iso.refl_hom,id_comp,comp_id] using k

theorem preservation (e : mk s = mk t) {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [MonoidalCategory C] [MonoidalCategory D] (c : I → C) (F : C ⥤ D)
    [F.LaxMonoidal] [F.OplaxMonoidal] (h : t.Preserved c F) : s.Preserved c F := by
  intro u
  obtain ⟨v,p,q⟩ := match_label e c F u
  rw [q,p,h v]

theorem excess (e : mk s = mk t) : s.excess = t.excess := by
  obtain ⟨v,_,p⟩ := match_label e Diagram.blank Counter.test (s.trivial _)
  have w := congrArg Counter.num p
  rw [Diagram.test_weight,Diagram.test_weight] at w
  rw [Diagram.excess,Diagram.excess,w]

end Block

namespace Diagram
variable {s : Diagram I a b}

/-- A component is independently two-colorable. This also counts isolated
vertices with no wires and through wires with no internal vertex. -/
theorem colorings_power (s : Diagram I a b) : ∃ n : ℕ, s.colorings = 2^n := by
  obtain ⟨n,N⟩ := Block.normal (Block.mk s)
  exact ⟨n,N.count_eq⟩

theorem contract (h : s.colorings = 2) :
    ∃ t : Diagram I a b, Block.mk s = Block.mk t ∧ t.Connected := by
  obtain ⟨n,N⟩ := Block.normal (Block.mk s)
  have E : n = 1 := Nat.pow_right_injective (by decide : 1 < 2)
    (N.count_eq.symm.trans (h.trans (pow_one _).symm))
  subst n
  exact Block.Piece.present N.one rfl rfl

theorem contract_tree (h : s.colorings = 2) (z : s.excess = 0) :
    ∃ t : Diagram I a b, Block.mk s = Block.mk t ∧ t.Tree := by
  obtain ⟨t,e,H⟩ := contract h
  exact ⟨t,e,H.cycles.2 ((Block.excess e).symm.trans z)⟩

theorem separable_iff : s.SeparableInvariant ↔ s.colorings = 2 := by
  refine ⟨SeparableInvariant.two,fun h => ?_⟩
  obtain ⟨t,e,H⟩ := contract h
  intro C D _ _ _ _ c F _ _ _
  exact Block.preservation e c F (H.preserved c F)

theorem frobenius_iff : s.FrobeniusInvariant ↔ s.colorings = 2 ∧ s.excess = 0 := by
  refine ⟨fun h => ⟨SeparableInvariant.two h.separable,h.zero_excess⟩,fun h => ?_⟩
  obtain ⟨t,e,H⟩ := contract_tree h.1 h.2
  intro C D _ _ _ _ c F _ _ _
  exact Block.preservation e c F (H.preserved c F)

end Diagram
end CatLib.StringDiagram
