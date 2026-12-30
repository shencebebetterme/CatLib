/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:05:25 +08:00
-/
module

public import CatLib.Classification.Modular.PerronClasses
public import CatLib.Classification.Modular.NondegenerateOrbit
public import CatLib.Classification.Modular.RuleClasses
public import CatLib.FusionCategory.Grothendieck.RealizationRules

/-! # Positive modular classes grouped by fusion tables -/

@[expose] public section
noncomputable section
namespace CatLib.ModularRankModel.Positive
open CategoryTheory FusionTable BraidedRealization
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u
variable {n : ℕ} {ι : Type*} (rows : ι → Entry) (rank : ∀ i, (rows i).rank = n)
    (sep : Entry.Separated rows)
    (cover : ∀ P : ModularRankModel.{u} n,
      ∃ i, Relabels (categoryRule ℂ P.carrier) (rows i).table)
    (r : ∀ i (P : Nondegenerate.{u,0} (rows i).laws), Nonempty (RibbonStructure P.val.C))

/-- Restrict the classification by rows to the positive locus. We use
the same equivalences and the same list of fusion rings. -/
def classesEquiv :
    Classes.{u} n ≃ Σ i, NondegenerateFiber.{u,0} (rows i).laws
      ((rows i).table.globalFPDim : ℂ) := by
  let e := braidedClassesEquiv rows rank sep cover
  let g := Equiv.sigmaCongrRight fun i => RibbonRealization.underlyingBraidedEquiv (rows i).laws (r i)
  let d (x : Σ i, Quotient (nondegenerateSetoid.{u,0} (rows i).laws)) :=
    classDimension (underlying x.2) = ((rows x.1).table.globalFPDim : ℂ)
  let split : {x // d x} ≃ Σ i, NondegenerateFiber.{u,0} (rows i).laws
      ((rows i).table.globalFPDim : ℂ) :=
    ⟨fun x => ⟨x.val.1,x.val.2,x.property⟩,
     fun y => ⟨⟨y.1,y.2.val⟩,y.2.property⟩,fun _ => rfl,fun _ => rfl⟩
  refine (perronClasses n).trans (((e.trans g).subtypeEquiv ?_).trans split)
  intro x
  obtain ⟨⟨i,q⟩,rfl⟩ := e.symm.surjective x
  rw [Equiv.trans_apply,e.apply_symm_apply]
  obtain ⟨P,rfl⟩ := Quotient.exists_rep q
  exact P.val.toRealization.pseudoUnitary_iff

include rank sep cover r in
theorem card_eq_sum [Fintype ι] :
    Nat.card (Classes.{u} n) = ∑ i, Nat.card (NondegenerateFiber.{u,0}
      (rows i).laws ((rows i).table.globalFPDim : ℂ)) := by
  let : ∀ i, Finite (Quotient (nondegenerateSetoid.{u,0} (rows i).laws)) :=
    fun i => finite_nondegenerate _
  exact (Nat.card_congr (classesEquiv rows rank sep cover r)).trans Nat.card_sigma

end CatLib.ModularRankModel.Positive
