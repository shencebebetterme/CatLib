/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:30:02 +08:00
-/
module

public import CatLib.FusionCategory.Grading.DimensionFour
public import CatLib.FusionCategory.Grothendieck.EquivalentTables
public import CatLib.FusionCategory.Grothendieck.TableRealization
public import CatLib.Models.TambaraYamagami.Catalog
public import CatLib.TensorCategory.CategorificationClasses
public import CatLib.TensorCategory.Functor.Equivalence.Laws

/-! # Recognizing the Ising fusion ring

The rank-three catalogue orders the basis as vacuum, spin, fermion.
Every tensor equivalence respects that labelling, as there are no nontrivial
based automorphisms of this ring. This lets us pass between marked and
unmarked classifications while retaining the Grothendieck ring identification.
-/

@[expose] public section
noncomputable section
namespace CatLib.Ising
open CategoryTheory MonoidalCategory TensorCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

/-- A specified isomorphism of based rings from the Ising ring to the
Grothendieck ring of the fusion category. -/
abbrev Marking (C : Type*) [Category* C] [FusionCategory ℂ C] :=
  Categorification (RankThree.table_laws .ising).basedRingData ℂ C

variable {C D : Type*} [Category* C] [FusionCategory ℂ C] [Category* D] [FusionCategory ℂ D]

/-- Read the multiplication table in the given marking. -/
theorem Marking.table (Q : Marking C) : categoryTable ℂ Q.indices = RankThree.table .ising := by
  let := SimpleClass.fintype ℂ C
  let X : FusionTable.Realization ℂ (RankThree.table_laws .ising) := ⟨C,Q⟩
  exact X.categoryTable_indices

/-- Recover the order-two Tambara–Yamagami labelling for the same simples. -/
theorem Marking.tambaraYamagami (Q : Marking C) (a b c : TambaraYamagami.Label (ZMod 2)) :
    let e := TambaraYamagami.isingLabels.symm.trans Q.indices
    fusionMultiplicity ℂ (e a).rep (e b).rep (e c).rep = TambaraYamagami.fusion a b c := by
  let t := TambaraYamagami.isingLabels
  change categoryTable ℂ Q.indices (t.symm a) (t.symm b) (t.symm c) = _
  rw [Q.table, TambaraYamagami.ising_table]
  simp [TambaraYamagami.table,t]

/-- In arbitrary universes the based ring criterion agrees with the
nonpointed dimension-four criterion. -/
theorem marking_iff :
    Nonempty (Marking C) ↔
      fusionGlobalFPDim (C := C) ℂ = 4 ∧ ¬ IsPointedTensorCategory (C := C) := by
  let := SimpleClass.fintype ℂ C
  constructor
  · rintro ⟨Q⟩
    have rank : Fintype.card (SimpleClass C) = 3 :=
      (Fintype.card_congr Q.indices).symm.trans (Fintype.card_fin _)
    have d : fusionGlobalFPDim (C := C) ℂ = 4 :=
      (RankThree.category_dimension_classification rank .ising).mp ⟨Q⟩
    refine ⟨d,fun h => ?_⟩
    have e := (pointed_iff_globalFPDim_eq_rank ℂ).mp h
    norm_num [d,rank] at e
  · rintro ⟨dim,np⟩
    exact FusionGrading.isingBasedRing_of_four_nonpointed dim np

private theorem fixed_labels (a b c : Fin 3)
    (u : RankThree.table .ising a a a = 1)
    (s : RankThree.table .ising b b c = 1)
    (f : RankThree.table .ising c c c = 0) :
    a = 0 ∧ b = 1 ∧ c = 2 := by
  revert a b c
  decide +kernel

/-- The ring has no nontrivial permutation preserving the structure constants. -/
theorem numbering_unique {e f : Fin 3 ≃ SimpleClass C}
    (he : categoryTable ℂ e = RankThree.table .ising)
    (hf : categoryTable ℂ f = RankThree.table .ising) : e = f := by
  let p := e.trans f.symm
  have mul (i j k : Fin 3) : RankThree.table .ising (p i) (p j) (p k) =
      RankThree.table .ising i j k := by
    calc
      _ = categoryTable ℂ f (p i) (p j) (p k) := by rw [hf]
      _ = categoryTable ℂ e i j k := by simp [categoryTable,p]
      _ = _ := by rw [he]
  obtain ⟨a,b,c⟩ := fixed_labels _ _ _ ((mul 0 0 0).trans rfl)
    ((mul 1 1 2).trans rfl) ((mul 2 2 2).trans rfl)
  ext i
  apply f.symm_apply_eq.mp
  change p i = i
  fin_cases i <;> assumption

/-- The marked vacuum represents the tensor unit. -/
theorem Marking.indices_unit (Q : Marking C) : Q.indices 0 = fusionUnitClass ℂ := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨e,hu,he⟩ := RankThree.model_numbering Q
  rwa [numbering_unique he Q.table] at hu

/-- The bijection of simple classes induced by a tensor equivalence
respects the prescribed labellings. -/
theorem Marking.map_indices (Q : Marking C) (R : Marking D)
    (E : C ≌ D) [E.functor.Additive] [E.functor.Linear ℂ] [E.functor.Monoidal] :
    Q.indices.trans (SimpleClass.equivOfEquivalence E) = R.indices :=
  numbering_unique ((categoryTable_of_equivalence (k := ℂ) E Q.indices).trans Q.table) R.table

/-- Transport the prescribed basis along a linear tensor equivalence. -/
def Marking.mapAlong (Q : Marking C) (E : C ≌ D) [E.functor.Additive]
    [E.functor.Linear ℂ] [E.functor.Monoidal] : Marking D :=
  (FusionTable.Realization.ofTable ℂ (RankThree.table_laws .ising) D _
    ((categoryTable_of_equivalence (k := ℂ) E Q.indices).trans Q.table)).identification

/-- Every linear tensor equivalence carries the marked simples to the
corresponding marked simples. -/
theorem Marking.map (Q : Marking C) (R : Marking D)
    (E : C ≌ D) [E.functor.Additive] [E.functor.Linear ℂ] [E.functor.Monoidal] (i : Fin 3) :
    Nonempty (E.functor.obj (Q.indices i).rep ≅ (R.indices i).rep) := by
  have h := Q.map_indices R E
  exact ⟨(SimpleClass.mapRepIso E.functor (Q.indices i)).symm ≪≫
    eqToIso (congrArg (fun f : Fin 3 ≃ SimpleClass D => (f i).rep) h)⟩

theorem Marking.based_iff (Q : Marking C) (R : Marking D) :
    Q.BasedEquivalent R ↔ IsTensorEquivalent ℂ C D := by
  rw [isTensorEquivalent_iff]
  constructor
  · rintro ⟨E,lin,⟨mon⟩,_⟩
    exact ⟨E,mon,Functor.additive_of_preserves_binary_products E.functor,lin⟩
  · rintro ⟨E,mon,add,lin⟩
    exact ⟨E,lin,⟨mon⟩,Q.map R E⟩

end CatLib.Ising
