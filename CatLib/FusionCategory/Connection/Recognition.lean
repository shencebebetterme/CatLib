/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:09:10 +08:00
-/
module

public import CatLib.FusionCategory.Connection.CompareActions
public import CatLib.FusionCategory.Connection.RightAction
public import CatLib.CategoryTheory.Monoidal.TensorLinkAdjunction
public import CatLib.FusionCategory.FusionChannels.TwoSidedRecognition

/-! # Reconstruction of a monoidal functor from a regular connection -/

@[expose] public section
noncomputable section
namespace CatLib.Connection
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


open Category ActionComparison
variable {k I : Type} [Field k] [IsAlgClosed k] [Fintype I] {R S : I → I → Prop}
    {C D : Type*} [Category.{0} C] [FusionCategory k C] [Category.{0} D] [FusionCategory k D]
    {V : I → C} {W : I → D} {X B : C} {Y L : D}
    {F : C ⥤ D} [F.Additive] [F.Linear k]

/-- Two commuting multiplicity-free translations by generators, one on each
side, determine the tensor structure up to linear monoidal equivalence. -/
theorem monoidal_of_cells (d : SchurGenerators k I C) (hd : d.obj = V)
    (b : Basis k V) (c : Basis k W) (e : ∀ i, W i ≅ F.obj (V i))
    (u : 𝟙_ D ≅ F.obj (𝟙_ C))
    (h : Vertical V (tensorRight X) R) (g : Vertical V (tensorLeft B) S)
    (l : Vertical W (tensorRight Y) R) (r : Vertical W (tensorLeft L) S)
    (same : cell b h g (RightAction.swap B X) = cell c l r (RightAction.swap L Y))
    (left : ∀ i : SimpleClass C, ∃ n, Nonempty (Retract i.rep (ActionLink.level B n)))
    (right : ∀ i : SimpleClass C, ∃ n, Nonempty (Retract i.rep (TensorLink.tower X n))) :
    Nonempty F.Monoidal := by
  obtain ⟨p,hp⟩ := match_edges e h l d hd b c
  obtain ⟨q,hq⟩ := match_edges e g r d hd b c
  have a : (TensorLink.ofNatIso p).Against q := by
    intro A
    rw [← assoc (q.hom.app A ▷ Y)]
    exact Matched.crossing (φ := RightAction.swap B X) (ψ := RightAction.swap L Y)
      d hd b c hp hq (by rw [same]; intros; rfl) A
  exact a.monoidal u left right

end CatLib.Connection
