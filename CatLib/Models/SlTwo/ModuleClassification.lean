/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:43:20 +08:00
-/
module

public import CatLib.Models.SlTwo.ModuleModels
public import CatLib.FusionCategory.Frobenius.DynkinTransport

/-! # Equivalence of SU(2) actions and realization of every ADE diagram

The indecomposable finite semisimple actions at each positive level are
classified up to module equivalence by their spin-half graphs. Each
diagram is realized by a connected separable algebra at a selected vertex,
including the exceptional cases E₆, E₇ and E₈.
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
theorem module_realization {G : RootedGraph.{u}} (shape : ∃ p, G.IsADEAt p (k+2)) :
    ∃ A : Mon (SU2 k), IsSeparableAlgebraObject A.X ∧
      Module.finrank ℂ (𝟙_ (SU2 k) ⟶ A.X) = 1 ∧
      FiniteAbelianCategory ℂ (RightModules A.X) ∧
      (∀ m : RightModules A.X, IsFiniteSemisimple m) ∧
      IsIndecomposableSemisimpleAction (C:=SU2 k) (M:=RightModules A.X) ∧
      ∃ e : SimpleClass (RightModules A.X) ≃ G.V, ∀ i j, G.adj (e i) (e j) =
        Module.finrank ℂ (j.rep ⟶ X ⊙ₗ i.rep) := by
  obtain ⟨A,sep,dim,size,_⟩ := model_of_rank (model_ranks hk shape)
  exact ⟨A,sep,dim,RightModules.finiteAbelian_of_separable ℂ A.X sep,
    RightModules.semisimple_of_fusion ℂ sep,
    RightModules.indecomposable_of_separable_of_finrank_one ℂ A.X sep dim,
    (ade_rightModules hk A.X sep dim).relabel (by omega) shape size⟩

/-- A prescribed adjacency matrix occurs precisely at its ADE level. -/
theorem module_realization_iff (G : RootedGraph.{u}) :
    (∃ p, G.IsADEAt p (k+2)) ↔
    ∃ A : Mon (SU2 k), IsSeparableAlgebraObject A.X ∧
      Module.finrank ℂ (𝟙_ (SU2 k) ⟶ A.X) = 1 ∧
      ∃ e : SimpleClass (RightModules A.X) ≃ G.V, ∀ i j, G.adj (e i) (e j) =
        Module.finrank ℂ (j.rep ⟶ X ⊙ₗ i.rep) := by
  constructor
  · intro shape
    obtain ⟨A,sep,dim,_,_,_,matchAdj⟩ := module_realization hk shape
    exact ⟨A,sep,dim,matchAdj⟩
  · rintro ⟨A,sep,dim,e,adj⟩
    exact (ade_rightModules hk A.X sep dim).shape_of_adjacency e adj

include hk in
theorem module_rank_iff (r : ℕ) :
    IsModuleRank k r ↔ ∃ A : Mon (SU2 k), IsSeparableAlgebraObject A.X ∧
      Module.finrank ℂ (𝟙_ (SU2 k) ⟶ A.X) = 1 ∧ Nat.card (SimpleClass (RightModules A.X)) = r := by
  constructor
  · intro ranks
    obtain ⟨A,sep,dim,size,_⟩ := model_of_rank ranks
    exact ⟨A,sep,dim,size⟩
  · rintro ⟨A,sep,dim,rfl⟩
    obtain ⟨G,e,shape,_⟩ := ade_rightModules hk A.X sep dim
    rw [Nat.card_congr e,Nat.card_eq_fintype_card]
    exact model_ranks hk shape

variable {M : Type*} [Category* M] [Abelian M] [Linear ℂ M] [MonoidalLeftAction (SU2 k) M]
    [LinearModuleCategory (SU2 k) M ℂ] [FiniteAbelianCategory ℂ M] [Nonempty (SimpleClass M)]
    (ss : ∀ m : M, IsFiniteSemisimple m)
    (irr : IsIndecomposableSemisimpleAction (C:=SU2 k) (M:=M))

include hk ss irr in
theorem module_rank : IsModuleRank k (Nat.card (SimpleClass M)) := by
  obtain ⟨G,e,shape,_⟩ := ade_moduleGraph hk M ss irr
  rw [Nat.card_congr e,Nat.card_eq_fintype_card]
  exact model_ranks hk shape

variable {N : Type*} [Category* N] [Abelian N] [Linear ℂ N] [MonoidalLeftAction (SU2 k) N]
    [LinearModuleCategory (SU2 k) N ℂ] [FiniteAbelianCategory ℂ N] [Nonempty (SimpleClass N)]
    (tt : ∀ m : N, IsFiniteSemisimple m)
    (jrr : IsIndecomposableSemisimpleAction (C:=SU2 k) (M:=N))

section
include hk ss irr tt jrr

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

theorem module_equiv_iff_rank :
    Nonempty (ModuleEquivalence (SU2 k) M N) ↔
      Nat.card (SimpleClass M) = Nat.card (SimpleClass N) := by
  obtain ⟨G,e,shape,adj⟩ := ade_moduleGraph hk M ss irr
  obtain ⟨H,f,shape',adj'⟩ := ade_moduleGraph hk N tt jrr
  rw [module_equiv_iff_graph_iso hk ss irr tt jrr e f adj adj',
    RootedGraph.unrootedIso_iff_card (by omega) shape shape',Nat.card_congr e,
    Nat.card_congr f,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]

theorem module_equiv_of_rank
    (size : Nat.card (SimpleClass M) = Nat.card (SimpleClass N)) :
    Nonempty (ModuleEquivalence (SU2 k) M N) :=
  (module_equiv_iff_rank hk ss irr tt jrr).mpr size

end

include hk ss irr in
theorem module_equiv_of_model (A : Mon (SU2 k)) (sep : IsSeparableAlgebraObject A.X)
    (dim : Module.finrank ℂ (𝟙_ (SU2 k) ⟶ A.X) = 1)
    (size : Nat.card (SimpleClass (RightModules A.X)) = Nat.card (SimpleClass M)) :
    Nonempty (ModuleEquivalence (SU2 k) M (RightModules A.X)) := by
  let := RightModules.linearModuleCategory ℂ A.X
  let := RightModules.finiteAbelian_of_separable ℂ A.X sep
  let tt := RightModules.semisimple_of_fusion ℂ sep
  let := RightModules.simple_regular_of_finrank_one ℂ A.X (tt _) dim
  let : Nonempty (SimpleClass (RightModules A.X)) := ⟨SimpleClass.of (RightModules.regular A.X)⟩
  exact module_equiv_of_rank hk ss irr tt
    (RightModules.indecomposable_of_separable_of_finrank_one ℂ A.X sep dim) size.symm

include hk ss irr in
/-- Every action has a representative on right modules whose algebra
is unique on its chosen carrier among connected separable algebras. -/
theorem module_model :
    ∃ A : Mon (SU2 k), IsSeparableAlgebraObject A.X ∧
      Module.finrank ℂ (𝟙_ (SU2 k) ⟶ A.X) = 1 ∧
      Nonempty (ModuleEquivalence (SU2 k) M (RightModules A.X)) ∧
      ∀ B : Mon (SU2 k), IsSeparableAlgebraObject B.X →
        Module.finrank ℂ (𝟙_ (SU2 k) ⟶ B.X) = 1 → Nonempty (B.X ≅ A.X) → Nonempty (B ≅ A) := by
  obtain ⟨A,sep,dim,size,unique⟩ := model_of_rank (module_rank hk ss irr)
  exact ⟨A,sep,dim,module_equiv_of_model hk ss irr A sep dim size,unique⟩

end CatLib.SlTwo.SU2
