/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:41:15 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Reduction
public import CatLib.TensorCategory.Equivariantization.InvolutionEquivalence
public import CatLib.TensorCategory.Deequivariantization.PointedRecovery

/-!
# Intrinsic recovery of an Izumi–Xu category

The order-two representation category of an Izumi equivariantization
is intrinsic as a central tensor subcategory. A tensor equivalence of
equivariantizations therefore already determines a tensor equivalence
before equivariantization.
-/

@[expose] public section
namespace CatLib.RankFive.Izumi
open CategoryTheory MonoidalCategory FusionCenter CyclicTwo CategoricalGroupAction TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000
set_option maxRecDepth 4000

/-- All nontrivial central invertible objects are isomorphic. -/
theorem central_uniqueness {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = table Model.izumiEquivariantization)
    (X Y : Center C) (i : IsTensorInvertible X) (j : IsTensorInvertible Y)
    (a : ¬ Nonempty (X ≅ 𝟙_ (Center C))) (b : ¬ Nonempty (Y ≅ 𝟙_ (Center C))) :
    Nonempty (X ≅ Y) := by
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ (Center C)
  let : Simple (𝟙_ (Center C)) := FusionCategory.simpleUnit ℂ
  obtain ⟨z,⟨f⟩,⟨sq⟩,_⟩ := central_involution h
  have inv : IsTensorInvertible z.rep := ⟨_,⟨sq⟩,⟨sq⟩⟩
  have eq (Z : Center C) [Simple Z] (t : IsTensorInvertible Z)
      (nz : ¬ Nonempty (Z ≅ 𝟙_ (Center C))) : SimpleClass.of Z = z :=
    ((central_invertible_iff h inv f _).mp
      (t.of_iso (SimpleClass.repOfIso Z).symm)).resolve_left
        (fun p => nz (SimpleClass.of_eq_iff.mp p))
  let := i.simple
  let := j.simple
  exact SimpleClass.of_eq_iff.mp ((eq X i a).trans (eq Y j b).symm)

variable {D D' : Type*} [Category* D] [FusionCategory ℂ D]
    [Category* D'] [FusionCategory ℂ D'] [CategoricalGroupAction Two D]
    [TensorGroupAction ℂ Two D] [CategoricalGroupAction Two D'] [TensorGroupAction ℂ Two D']
    {e : Fin 5 ≃ SimpleClass (EquivariantObject Two D)}
    {e' : Fin 5 ≃ SimpleClass (EquivariantObject Two D')}

local notation "T" => table Model.izumiEquivariantization
local notation "R" => RankFour.Model.nearGroupC3Six.table

/-- A single Izumi fusion table guarantees that the equivariantizations
determine the action up to equivariant tensor equivalence. -/
theorem equivariant_iff (h' : categoryTable ℂ e' = T) :
    IsTensorEquivalent ℂ (EquivariantObject Two D) (EquivariantObject Two D') ↔
      IsEquivariantlyEquivalent ℂ Two D D' :=
  EquivariantObject.tensor_equivalent_iff_of_central_uniqueness (central_uniqueness h')

/-- Any tensor equivalence of the equivariantizations recovers a tensor
equivalence of their underlying categories. Only one fusion table must
be specified. -/
theorem recover_equivalence (h' : categoryTable ℂ e' = T)
    (t : IsTensorEquivalent ℂ (EquivariantObject Two D) (EquivariantObject Two D')) :
    IsTensorEquivalent ℂ D D' :=
  ((equivariant_iff h').mp t).forget

/-- The underlying fusion table and the permutation of simples are forced
for every presentation as a two-element equivariantization. -/
theorem recovered (h : categoryTable ℂ e' = T) :
    ∃ f : Fin 4 ≃ SimpleClass D', categoryTable ℂ f = R ∧
      ∀ i : SimpleClass D', SimpleClass.mapEquivalence (act D' flip) i = fusionDualClass ℂ i := by
  obtain ⟨M,c,b,z,t,f,hf,_,r⟩ := tensor_reduction h
  obtain ⟨E,m,a,l⟩ := (isTensorEquivalent_iff ℂ _ _).mp (recover_equivalence h r.symm)
  have p := (categoryTable_of_equivalence (k := ℂ) E f).trans hf
  exact ⟨_,p,acts_by_dual p ((Nat.card_congr e').symm.trans (Nat.card_fin _))⟩

/-- Each simple of the multiplicity-six quotient fixes a summand. -/
theorem near_group_support : (R).DiagonalSupport := by
  unfold FusionTable.DiagonalSupport
  decide +kernel

/-- The full comparison criterion uses only a tensor equivalence and
a monoidal comparison of the two generators. No coherence data or
fusion table on the other side is required. -/
theorem tensor_equivalent_iff_flip (h : categoryTable ℂ e = T) :
    IsTensorEquivalent ℂ (EquivariantObject Two D) (EquivariantObject Two D') ↔
      ∃ (E : D ≌ D') (_ : E.functor.Monoidal), E.functor.Linear ℂ ∧
        MonoidallyIsomorphic (E.functor ⋙ act D' flip) (act D flip ⋙ E.functor) := by
  let := SimpleClass.fintype ℂ D
  obtain ⟨f,hf,_⟩ := recovered h
  let := near_group_support.universal_trivial hf
  rw [← equivariantly_equivalent_iff_flip]
  exact ⟨fun t => ((equivariant_iff h).mp t.symm).symm, fun q => q.equivariantization⟩

end CatLib.RankFive.Izumi
