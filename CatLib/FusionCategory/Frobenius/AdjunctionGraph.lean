/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:01:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.EdgeRatios
public import CatLib.CategoryTheory.Semisimple.AdjunctionCongruence
public import CatLib.FusionCategory.FusionChannels.SimpleTensorator
public import CatLib.FusionCategory.Frobenius.ModuleDynkin

/-! # Recognizing self-adjoint functors below spectral radius two

An equivalence of the simple labels intertwining the two incidence
matrices lifts to a linear equivalence intertwining evaluations. The
comparison is normalized by the edge weights of the two adjunctions.
-/

@[expose] public section
namespace CatLib.Semisimple
open CategoryTheory Frobenius.SmallGraph
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {k : Type} [Field k] [IsAlgClosed k]
    {M N : Type*} [Category.{0} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Category.{0} N] [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    {F : M ⥤ M} {G : N ⥤ N} [F.Additive] [F.Linear k] [G.Additive] [G.Linear k]
    (ss : ∀ x : M, IsFiniteSemisimple x) (tt : ∀ y : N, IsFiniteSemisimple y)
    (a : F ⊣ F) (b : G ⊣ G) (t : k)
    (left : ∀ x, a.unit.app x ≫ a.counit.app x = t • 𝟙 x)
    (right : ∀ y, b.unit.app y ≫ b.counit.app y = t • 𝟙 y)
    [Fintype (SimpleClass M)] (m : SimpleClass M → SimpleClass M → ℕ)
    (sym : ∀ i j, m i j = m j i)
    {r : ℝ} (d : SimpleClass M → ℝ) (pos : ∀ i, 0 < d i)
    (fp : ∀ i, ∑ j, (m i j : ℝ) * d j = r * d i)
    (e : SimpleClass M ≃ SimpleClass N)
    (source : ∀ i j, Module.finrank k (j.rep ⟶ F.obj i.rep) = m i j)
    (target : ∀ i j, Module.finrank k ((e j).rep ⟶ G.obj (e i).rep) = m i j)

include ss tt left right sym pos fp source target in
theorem equivalence_of_adjunction_graph (small : r < 2) :
    ∃ E : M ≌ N, E.functor.Linear k ∧ (∀ i : SimpleClass M, Nonempty (E.functor.obj i.rep ≅ (e i).rep)) ∧
      ∃ T : E.functor ⋙ G ≅ F ⋙ E.functor, ∀ x,
        G.map (T.hom.app x) ≫ T.hom.app (F.obj x) ≫ E.functor.map (a.counit.app x) =
          b.counit.app (E.functor.obj x) := by
  let v := (Fintype.equivFin (SimpleClass M)).symm
  let P : ChannelComparison.Labels (fun i => (v i).rep) := ⟨v,fun _ => Iso.refl _⟩
  let Q : ChannelComparison.Labels (fun i => (e (v i)).rep) := ⟨v.trans e,fun _ => Iso.refl _⟩
  obtain ⟨E,lin,⟨p⟩⟩ := P.equivalence_of_semisimple (k:=k) Q ss tt
  have iso (i : SimpleClass M) : Nonempty (E.functor.obj i.rep ≅ (e i).rep) := by
    obtain ⟨j,rfl⟩ := v.surjective i
    exact ⟨(p j).symm⟩
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  let (i : SimpleClass M) : Simple (E.functor.obj i.rep) := simple_obj E.functor _
  have labels (i : SimpleClass M) : SimpleClass.of (E.functor.obj i.rep) = e i :=
    (SimpleClass.of_eq_iff.mpr (iso i)).trans (SimpleClass.of_rep _)
  have entry (i j : SimpleClass M) :
      Module.finrank k (E.functor.obj j.rep ⟶ G.obj (E.functor.obj i.rep)) = m i j :=
    (Linear.homCongr k (iso j).some (G.mapIso (iso i).some)).finrank_eq.trans (target i j)
  have edge := simple m sym d pos fp small
  obtain ⟨A⟩ := exists_adjunctionFrame (fun i : SimpleClass M => i.rep) m (Equiv.refl _)
    (fun i => SimpleClass.of_rep i) ss a source edge sym t (fun i => left _)
  obtain ⟨B⟩ := exists_adjunctionFrame (fun i : SimpleClass M => E.functor.obj i.rep) m e
    labels tt b entry edge sym t (fun i => right _)
  exact ⟨E,lin,iso,A.intertwiner E.functor B (split_of_isAlgClosed M k) ss sym
    (edge_ratios m sym d pos fp A.z B.z (fun i => (A.row i).trans (B.row i).symm) small)⟩

end CatLib.Semisimple

namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped Classical MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {C M N : Type*} [Category* C] [FusionCategory ℂ C]
    [Category.{0} M] [Abelian M] [Linear ℂ M] [FiniteAbelianCategory ℂ M]
    [Category.{0} N] [Abelian N] [Linear ℂ N] [FiniteAbelianCategory ℂ N]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    [LinearModuleCategory C M ℂ] [LinearModuleCategory C N ℂ]
    [Nonempty (SimpleClass M)]

/-- A matching of action graphs for a self-dual object of small dimension
identifies both the endofunctors and the evaluation of the self-duality. -/
theorem equivalence_of_action_graph {X : C} [ExactPairing X X] {t : ℂ}
    (small : fusionFPDim ℂ X < 2) (loop : η_ X X ≫ ε_ X X = t • 𝟙 (𝟙_ C))
    (ss : ∀ x : M, IsFiniteSemisimple x) (tt : ∀ y : N, IsFiniteSemisimple y)
    (irr : IsIndecomposableSemisimpleAction (C:=C) (M:=M))
    (e : SimpleClass M ≃ SimpleClass N)
    (adj : ∀ s u, moduleActionMatrix ℂ X (e u) (e s) = moduleActionMatrix ℂ X u s) :
    ∃ E : M ≌ N, E.functor.Linear ℂ ∧ (∀ i : SimpleClass M, Nonempty (E.functor.obj i.rep ≅ (e i).rep)) ∧
      ∃ T : E.functor ⋙ actionLeft N X ≅ actionLeft M X ⋙ E.functor, ∀ x,
        X ⊴ₗ T.hom.app x ≫ T.hom.app (X ⊙ₗ x) ≫
          E.functor.map ((actionDualAdjunction M X X).counit.app x) =
            (actionDualAdjunction N X X).counit.app (E.functor.obj x) := by
  let := SimpleClass.fintype ℂ M
  let m (i j : SimpleClass M) := Module.finrank ℂ (j.rep ⟶ X ⊙ₗ i.rep)
  obtain ⟨sym,d,pos,fp⟩ := selfdual_action_graph M ss irr X m (fun _ _ => rfl)
  let : (actionLeft M X).Additive := Functor.additive_of_preserves_binary_products _
  let : (actionLeft N X).Additive := Functor.additive_of_preserves_binary_products _
  exact Semisimple.equivalence_of_adjunction_graph ss tt (actionDualAdjunction M X X)
    (actionDualAdjunction N X X) t (actionDualAdjunction_loop M loop)
    (actionDualAdjunction_loop N loop) m sym d pos fp e (fun _ _ => rfl)
    (fun i j => Int.ofNat_injective (adj i j)) small

end CatLib
