/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:43:20 +08:00
-/
module

public import CatLib.Models.SlTwo.ModuleModels
public import CatLib.Models.SlTwo.ModulePresentation

/-! # Equivalence of SU(2) actions and realization of the A, D and E₆ diagrams

The indecomposable finite semisimple actions at each positive level are
classified up to module equivalence by their spin-half graphs. This
includes E₇ and E₈. Existence is separate and uses a separable algebra
at a selected vertex.
-/

@[expose] public section
namespace CatLib.SlTwo.SU2
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
universe u v
variable {k : ℕ} (hk : 1 ≤ k)
local notation "X" => line k (Fin.mk 1 (Nat.lt_succ_of_le hk))

/-- Realize a prescribed diagram on a finite semisimple indecomposable
module category, presented as right modules over a separable algebra. -/
theorem module_realization {G : RootedGraph.{u}} (shape : ∃ p, G.IsADEAt p (k+2))
    (seven : k ≠ 16 ∨ Fintype.card G.V ≠ 7) (eight : k ≠ 28 ∨ Fintype.card G.V ≠ 8) :
    ∃ A : Mon (SU2 k), IsSeparableAlgebraObject A.X ∧
      Module.finrank ℂ (𝟙_ (SU2 k) ⟶ A.X) = 1 ∧
      FiniteAbelianCategory ℂ (RightModules A.X) ∧
      (∀ m : RightModules A.X, IsFiniteSemisimple m) ∧
      IsIndecomposableSemisimpleAction (C:=SU2 k) (M:=RightModules A.X) ∧
      ∃ e : SimpleClass (RightModules A.X) ≃ G.V, ∀ i j, G.adj (e i) (e j) =
        Module.finrank ℂ (j.rep ⟶ X ⊙ₗ i.rep) := by
  obtain ⟨A,sep,dim,size,_⟩ := model_of_rank (model_ranks hk shape seven eight)
  exact ⟨A,sep,dim,RightModules.finiteAbelian_of_separable ℂ A.X sep,
    RightModules.semisimple_of_fusion ℂ sep,
    RightModules.indecomposable_of_separable_of_finrank_one ℂ A.X sep dim,
    (ade_rightModules hk A.X sep dim).relabel (by omega) shape size⟩

variable {M : Type*} [Category* M] [Abelian M] [Linear ℂ M] [MonoidalLeftAction (SU2 k) M]
    [LinearModuleCategory (SU2 k) M ℂ] [FiniteAbelianCategory ℂ M] [Nonempty (SimpleClass M)]
    (ss : ∀ m : M, IsFiniteSemisimple m)
    (irr : IsIndecomposableSemisimpleAction (C:=SU2 k) (M:=M))

include hk ss irr in
theorem module_equiv_of_model (A : Mon (SU2 k)) (sep : IsSeparableAlgebraObject A.X)
    (dim : Module.finrank ℂ (𝟙_ (SU2 k) ⟶ A.X) = 1)
    (size : Nat.card (SimpleClass (RightModules A.X)) = Nat.card (SimpleClass M)) :
    Nonempty (ModuleEquivalence (SU2 k) M (RightModules A.X)) := by
  obtain ⟨G,e,shape,adj⟩ := ade_moduleGraph hk M ss irr
  obtain ⟨f,matchAdj⟩ := (ade_rightModules hk A.X sep dim).relabel (by omega) shape
    (size.trans ((Nat.card_congr e).trans Nat.card_eq_fintype_card))
  obtain ⟨u,h⟩ := (RootedGraph.unrootedIso_iff_action ℂ e f X adj matchAdj).mp
    ⟨Equiv.refl _,fun _ _ => rfl⟩
  exact module_equiv_of_action hk ss irr A sep dim u h

variable {N : Type*} [Category* N] [Abelian N] [Linear ℂ N] [MonoidalLeftAction (SU2 k) N]
    [LinearModuleCategory (SU2 k) N ℂ] [FiniteAbelianCategory ℂ N] [Nonempty (SimpleClass N)]
    (tt : ∀ m : N, IsFiniteSemisimple m)
    (jrr : IsIndecomposableSemisimpleAction (C:=SU2 k) (M:=N))

include hk ss irr tt jrr

theorem module_equiv_of_rank
    (size : Nat.card (SimpleClass M) = Nat.card (SimpleClass N)) :
    Nonempty (ModuleEquivalence (SU2 k) M N) := by
  obtain ⟨G,e,shape,adj⟩ := ade_moduleGraph hk M ss irr
  obtain ⟨f,matchAdj⟩ := (ade_moduleGraph hk N tt jrr).relabel (by omega) shape
    (size.symm.trans ((Nat.card_congr e).trans Nat.card_eq_fintype_card))
  obtain ⟨u,h⟩ := (RootedGraph.unrootedIso_iff_action ℂ e f X adj matchAdj).mp
    ⟨Equiv.refl _,fun _ _ => rfl⟩
  obtain ⟨E,_⟩ := (data k).spinHalf_recognition hk ss tt irr jrr u h
  exact ⟨E⟩

omit [Nonempty (SimpleClass N)] in
/-- The comparison works with any choice of vertex labels. -/
theorem module_equiv_iff_graph_iso {G : RootedGraph.{u}} {H : RootedGraph.{v}}
    (a : SimpleClass M ≃ G.V) (b : SimpleClass N ≃ H.V)
    (ga : ∀ i j, G.adj (a i) (a j) = Module.finrank ℂ (j.rep ⟶ X ⊙ₗ i.rep))
    (gb : ∀ i j, H.adj (b i) (b j) = Module.finrank ℂ (j.rep ⟶ X ⊙ₗ i.rep)) :
    Nonempty (ModuleEquivalence (SU2 k) M N) ↔ G.UnrootedIso H := by
  constructor
  · rintro ⟨F⟩
    exact RootedGraph.unrootedIso_of_moduleEquivalence ℂ a b X ga gb F
  · intro g
    obtain ⟨u,h⟩ := (RootedGraph.unrootedIso_iff_action ℂ a b X ga gb).mp g
    obtain ⟨E,_⟩ := (data k).spinHalf_recognition hk ss tt irr jrr u h
    exact ⟨E⟩

end CatLib.SlTwo.SU2
