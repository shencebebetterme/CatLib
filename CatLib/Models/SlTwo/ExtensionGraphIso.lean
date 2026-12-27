/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:27:41 +08:00
-/
module

public import CatLib.Models.SlTwo.ExtensionClassification
public import CatLib.TwoCategory.ChangeAlgebra
public import CatLib.TensorCategory.Module.RestrictionDominant

/-! # The algebra isomorphism criterion for SU(2) extension graphs

At a fixed level the number of vertices determines the connected étale
algebra except for the remaining E₈ case. Conversely, an algebra isomorphism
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
variable {k : ℕ} {A B : Mon (SU2 k)}

theorem mon_iso_of_module_rank (ha : IsConnectedEtaleAlgebraObject ℂ A.X)
    (hb : IsConnectedEtaleAlgebraObject ℂ B.X)
    (other : k ≠ 28 ∨ Nat.card (SimpleClass (RightModules A.X)) ≠ 8)
    (rank : Nat.card (SimpleClass (RightModules A.X)) = Nat.card (SimpleClass (RightModules B.X))) :
    Nonempty (A ≅ B) := by
  obtain ⟨s,hs,_⟩ := extension_support_rank A.X ha ((standard_positive k).twist_eq_id ha)
  obtain ⟨R,_,_,unique⟩ := (extension_classification _ _ other).mpr (by
    rcases hs with t|t|t|t <;> omega)
  exact ⟨(unique A ha rfl).some ≪≫ (unique B hb rank.symm).some.symm⟩

/-- The comparison uses arbitrary enumerations of the graphs. Neither
the choice of root nor a choice of representatives is part of the test. -/
theorem mon_iso_iff_graph_iso (ha : IsConnectedEtaleAlgebraObject ℂ A.X)
    (hb : IsConnectedEtaleAlgebraObject ℂ B.X)
    (other : k ≠ 28 ∨ Nat.card (SimpleClass (RightModules A.X)) ≠ 8)
    {G H : RootedGraph} (a : SimpleClass (RightModules A.X) ≃ G.V)
    (b : SimpleClass (RightModules B.X) ≃ H.V) (X : SU2 k)
    (ga : ∀ i j, G.adj (a i) (a j) = Module.finrank ℂ (j.rep ⟶ X ⊙ₗ i.rep))
    (gb : ∀ i j, H.adj (b i) (b j) = Module.finrank ℂ (j.rep ⟶ X ⊙ₗ i.rep)) :
    Nonempty (A ≅ B) ↔ ∃ e : G.V ≃ H.V, ∀ i j, H.adj (e i) (e j) = G.adj i j := by
  constructor
  · rintro ⟨u⟩
    obtain ⟨e,h⟩ := RightModules.actionMatrices_of_iso ℂ u
    refine ⟨a.symm.trans (e.trans b),fun i j => ?_⟩
    obtain ⟨i,rfl⟩ := a.surjective i
    obtain ⟨j,rfl⟩ := a.surjective j
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply,ga,gb]
    have same := h X i j
    unfold moduleActionMatrix at same
    exact_mod_cast same
  · rintro ⟨e,_⟩
    exact mon_iso_of_module_rank ha hb other (Nat.card_congr (a.trans (e.trans b.symm)))

end SlTwo.SU2
end CatLib
