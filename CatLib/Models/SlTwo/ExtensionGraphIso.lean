/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:27:41 +08:00
-/
module

public import CatLib.Models.SlTwo.ExtensionSeries
public import CatLib.Models.SlTwo.ModuleClassification
public import CatLib.FusionCategory.Morita.CommutativeAlgebras
public import CatLib.TensorCategory.Module.RestrictionDominant

/-! # The algebra isomorphism criterion for SU(2) extension graphs

At a fixed level the number of vertices determines the connected étale
algebra, including in the E₈ case. Conversely, an algebra isomorphism
transports the entire action on the category of right modules.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

/-- Restrict along an algebra isomorphism to match all the action
matrices on simple modules, without imposing conditions on the algebras. -/
theorem RightModules.actionMatrices_of_iso (k : Type*) [Field k]
    {C : Type*} [Category* C] [FusionCategory k C] {A B : Mon C} (i : A ≅ B) :
    ∃ e : SimpleClass (RightModules A.X) ≃ SimpleClass (RightModules B.X),
      ∀ (X : C) s t, moduleActionMatrix k X (e t) (e s) =
        moduleActionMatrix (M:=RightModules A.X) k X t s := by
  let T := TwoCategory.rightModulesEquivalence i
  let : T.toFunctor.Additive := inferInstanceAs (RightModules.restrictScalars i.inv.hom).Additive
  let : T.toFunctor.Linear k := inferInstanceAs ((RightModules.restrictScalars i.inv.hom).Linear k)
  exact ⟨SimpleClass.equivOfEquivalence (RightModules.restrictIsoEquivalence i.symm),
    T.moduleActionMatrix_map k⟩

namespace SlTwo.SU2
universe u v
variable {k : ℕ} {A B : Mon (SU2 k)}

theorem mon_iso_of_module_rank (ha : IsConnectedEtaleAlgebraObject ℂ A.X)
    (hb : IsConnectedEtaleAlgebraObject ℂ B.X)
    (rank : Nat.card (SimpleClass (RightModules A.X)) = Nat.card (SimpleClass (RightModules B.X))) :
    Nonempty (A ≅ B) := by
  by_cases hk : 1 ≤ k
  · let := RightModules.linearModuleCategory ℂ A.X
    let := RightModules.finiteAbelian_of_separable ℂ A.X ha.1.2
    let ss := RightModules.semisimple_of_fusion ℂ ha.1.2
    let := RightModules.simple_regular_of_finrank_one ℂ A.X (ss _) ha.2
    let : Nonempty (SimpleClass (RightModules A.X)) := ⟨SimpleClass.of (RightModules.regular A.X)⟩
    obtain ⟨E⟩ := module_equiv_of_model hk ss
      (RightModules.indecomposable_of_separable_of_finrank_one ℂ A.X ha.1.2 ha.2)
      B hb.1.2 hb.2 rank.symm
    exact IsConnectedEtaleAlgebraObject.iso_of_moduleEquivalence ha hb E
  · obtain ⟨_,hs,_⟩ := extension_support_rank A.X ha ((standard_positive k).twist_eq_id ha)
    have r : Nat.card (SimpleClass (RightModules A.X)) = k+1 := by
      rcases hs with t|t|t|t <;> omega
    exact ⟨(vacuum_unique A ha r).some.symm ≪≫ (vacuum_unique B hb (rank.symm.trans r)).some⟩

/-- The comparison uses arbitrary enumerations of the graphs. Neither
the choice of root nor a choice of representatives is part of the test. -/
theorem mon_iso_iff_graph_iso (ha : IsConnectedEtaleAlgebraObject ℂ A.X)
    (hb : IsConnectedEtaleAlgebraObject ℂ B.X)
    {G : RootedGraph.{u}} {H : RootedGraph.{v}} (a : SimpleClass (RightModules A.X) ≃ G.V)
    (b : SimpleClass (RightModules B.X) ≃ H.V) (X : SU2 k)
    (ga : ∀ i j, G.adj (a i) (a j) = Module.finrank ℂ (j.rep ⟶ X ⊙ₗ i.rep))
    (gb : ∀ i j, H.adj (b i) (b j) = Module.finrank ℂ (j.rep ⟶ X ⊙ₗ i.rep)) :
    Nonempty (A ≅ B) ↔ ∃ e : G.V ≃ H.V, ∀ i j, H.adj (e i) (e j) = G.adj i j := by
  constructor
  · rintro ⟨u⟩
    obtain ⟨e,h⟩ := RightModules.actionMatrices_of_iso ℂ u
    exact (RootedGraph.unrootedIso_iff_action ℂ a b X ga gb).mpr ⟨e,h X⟩
  · rintro ⟨e,_⟩
    exact mon_iso_of_module_rank ha hb (Nat.card_congr (a.trans (e.trans b.symm)))

end SlTwo.SU2
end CatLib
