/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:00:05 +08:00
-/
module

public import CatLib.Modular.WZW.ClosedModule
public import CatLib.Modular.WZW.BoundedAbove
public import CatLib.Modular.WZW.MaximalLoop
public import CatLib.Modular.WZW.ProbeSeparation
public import CatLib.Modular.WZW.TripleEdgeAction
public import CatLib.CategoryTheory.Abelian.SeparatedExtensions

/-! # Splitting up to the first affine wall

Arbitrary type-one probes distinguish the interior and wall simples.
The labels of a summand and the quantum-group parameter can therefore
be tracked separately even at the first wall.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory MonoidalCategory Limits
open DynkinType
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {t : DynkinType} {k : ℕ} (hk : 1 ≤ k)

theorem DynkinType.LongestAction.loop_closed (h : t.LongestAction k) (a : Weight t (k+1))
    (Y : t.TypeOneModules k) :
    (h.loop Y).app (a.closedModule hk) = t.probeValue k Y a.val • 𝟙 (a.closedModule hk) :=
  h.loop_top Y a.val (a.closedVector_highest hk).proj
    (a.closedVector_highest hk).ne_zero (a.closed_top hk).le

theorem Weight.closed_extension_split (a b : Weight t (k+1)) {X : t.TypeOneModules k}
    (i : b.closedModule hk ⟶ X) (p : X ⟶ a.closedModule hk) (z : i ≫ p = 0)
    (h : (ShortComplex.mk i p z).ShortExact) : IsSplitEpi p := by
  by_cases he : a = b
  · subst b
    exact a.closed_selfExtension_split hk i p z h
  obtain ⟨Y,hY⟩ := t.exists_probe_ne k hk he
  let e := t.longestAction k
  exact splitEpi_of_distinct_scalars h (e.loop Y)
    (e.loop_closed hk a Y) (e.loop_closed hk b Y) hY

namespace DynkinType.BoundedAbove
variable {X : t.TypeOneModules k}

theorem simple_closed (h : BoundedAbove X (k+1)) [Simple X] :
    ∃ a : Weight t (k+1), Nonempty (X ≅ a.closedModule hk) := by
  obtain ⟨a,x,hx,_⟩ := h.highest
  exact ⟨a,a.iso_closed_of_highest hk hx⟩

theorem decomposition_closed (h : BoundedAbove X (k+1)) :
    ∃ (n : ℕ) (f : Fin n → Weight t (k+1)), Nonempty (X ≅ ⨁ fun i => (f i).closedModule hk) := by
  refine HasFiniteLength.decomposition_of_split (fun a : Weight t (k+1) => a.closedModule hk)
    (LocallyFinite.finite_length ℂ X) ?_ (Weight.closed_extension_split hk)
  rintro S hs ⟨U,i,p,hi,hp⟩
  exact ((h.of_mono i).of_epi p).simple_closed hk

include hk in
theorem semisimple_closed (h : BoundedAbove X (k+1)) : IsFiniteSemisimple X := by
  obtain ⟨n,f,e⟩ := h.decomposition_closed hk
  exact ⟨n,fun i => (f i).closedModule hk,fun i => inferInstance,e⟩

end DynkinType.BoundedAbove

theorem Weight.tensor_decomposition_closed (a b : Weight t k)
    (h : t.level a.val + t.level b.val ≤ k+1) :
    ∃ (n : ℕ) (f : Fin n → Weight t (k+1)),
      Nonempty (a.integrableModule ⊗ b.integrableModule ≅ ⨁ fun i => (f i).closedModule hk) := by
  have ha : BoundedAbove a.integrableModule (t.level a.val) := a.integrable_level
  have hb : BoundedAbove b.integrableModule (t.level b.val) := b.integrable_level
  exact ((ha.tensor hb).mono h).decomposition_closed hk

end CatLib.WZW
