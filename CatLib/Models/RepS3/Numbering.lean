/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:58:49 +08:00
-/
module

public import CatLib.Models.RepS3.Models
public import CatLib.FusionCategory.FSymbol.Transport
public import CatLib.Models.RankThree.Tables
public import CatLib.FusionCategory.Grothendieck.MarkedTable
public import CatLib.FusionCategory.Grothendieck.TableDimension
public import CatLib.FusionRing.RankThree.WeakIntegrality

/-! # Recovering the labelled S₃ normal form from the fusion ring

The rank-three catalogue orders the simples as the unit, plane and sign.
For coefficient calculations we swap the last two, as in the orthogonal
recoupling. The ring has no nonidentity symmetry of its basis.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepS3
open CategoryTheory MonoidalCategory FSymbol Symbols TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

/-- A specified identification of the Grothendieck ring with the S₃ row. -/
abbrev Marking (C : Type*) [Category* C] [FusionCategory ℂ C] :=
  Categorification (RankThree.table_laws .repS3).basedRingData ℂ C

/-- A choice of trivalent bases in the normal form of the pentagon. -/
structure Presentation (C : Type*) [Category* C] [FusionCategory ℂ C] where
  basis : Realization ℂ C N
  unit : 𝟙_ C ≅ basis.X 0
  unital : basis.IsUnital 0 unit
  generates : basis.Generates
  parameter : Phase
  assoc : basis.fSymbol = symbol parameter

def TensorModel.presentation (z : Phase) : Presentation (TensorModel z) :=
  ⟨basis z, Iso.refl _, unital z, generates z, z, associator z⟩

def BraidedModel.presentation (r : Phase) : Presentation (BraidedModel r) :=
  ⟨basis r, Iso.refl _, unital r, generates r, trivial, associator r⟩

variable {C D : Type*} [Category* C] [FusionCategory ℂ C] [Category* D] [FusionCategory ℂ D]

theorem Marking.table (Q : Marking C) : categoryTable ℂ Q.indices = RankThree.table .repS3 :=
  (RankThree.table_laws .repS3).marking_table Q

theorem Marking.dimension (Q : Marking C) : fusionGlobalFPDim (C := C) ℂ = 6 := by
  let := SimpleClass.fintype ℂ C
  rw [← categoryTable_globalFPDim ℂ Q.indices, Q.table]
  exact RankThree.repS3_globalFPDim

private theorem row (a b c : Fin 3) :
    RankThree.table .repS3 (Equiv.swap 1 2 a) (Equiv.swap 1 2 b) (Equiv.swap 1 2 c) =
      if N a b c then 1 else 0 := by
  revert a b c
  decide +kernel

/-- The multiplication table admits no nonidentity relabelling. -/
theorem trivial_automorphisms : (RankThree.table .repS3).HasTrivialAutomorphisms := by
  decide +kernel

theorem numbering_unique {e f : Fin 3 ≃ SimpleClass C}
    (he : categoryTable ℂ e = RankThree.table .repS3)
    (hf : categoryTable ℂ f = RankThree.table .repS3) : e = f :=
  trivial_automorphisms.numbering_unique he hf

/-- The marked vacuum represents the tensor unit. -/
theorem Marking.indices_unit (Q : Marking C) : Q.indices 0 = fusionUnitClass ℂ :=
  (RankThree.table_laws .repS3).marking_unit Q

/-- A tensor equivalence respects the prescribed labellings. -/
theorem Marking.map_indices (Q : Marking C) (R : Marking D)
    (E : C ≌ D) [E.functor.Additive] [E.functor.Linear ℂ] [E.functor.Monoidal] :
    Q.indices.trans (SimpleClass.equivOfEquivalence E) = R.indices :=
  (RankThree.table_laws .repS3).map_indices Q R E trivial_automorphisms

/-- Transport the prescribed basis along a linear tensor equivalence. -/
def Marking.mapAlong (Q : Marking C) (E : C ≌ D) [E.functor.Additive]
    [E.functor.Linear ℂ] [E.functor.Monoidal] : Marking D :=
  (RankThree.table_laws .repS3).mapMarking Q E

/-- Every linear tensor equivalence carries the marked simples to the
corresponding marked simples. -/
theorem Marking.map (Q : Marking C) (R : Marking D)
    (E : C ≌ D) [E.functor.Additive] [E.functor.Linear ℂ] [E.functor.Monoidal] (i : Fin 3) :
    Nonempty (E.functor.obj (Q.indices i).rep ≅ (R.indices i).rep) :=
  (RankThree.table_laws .repS3).map_simple Q R E trivial_automorphisms i

theorem Marking.based_iff (Q : Marking C) (R : Marking D) :
    Q.BasedEquivalent R ↔ IsTensorEquivalent ℂ C D :=
  (RankThree.table_laws .repS3).based_iff Q R trivial_automorphisms

/-- The standard bases have exactly the specified Grothendieck ring. -/
def Presentation.marking (P : Presentation C) : Marking C :=
  (FusionTable.Realization.ofTable ℂ (RankThree.table_laws .repS3) C
    ((Equiv.swap 1 2).trans (P.basis.classes P.generates)) (by
      funext i j k
      rw [categoryTable, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
        P.basis.classes_multiplicity P.generates]
      simpa using (row (Equiv.swap 1 2 i) (Equiv.swap 1 2 j) (Equiv.swap 1 2 k)).symm)).identification

theorem Presentation.map (P : Presentation C) (Q : Presentation D) (E : C ≌ D)
    [E.functor.Additive] [E.functor.Linear ℂ] [E.functor.Monoidal] :
    ∀ i, Nonempty (E.functor.obj (P.basis.X i) ≅ Q.basis.X i) := by
  intro i
  have h := P.marking.map Q.marking E (Equiv.swap 1 2 i)
  change Nonempty (E.functor.obj (P.basis.classes P.generates
    (Equiv.swap 1 2 (Equiv.swap 1 2 i))).rep ≅
    (Q.basis.classes Q.generates (Equiv.swap 1 2 (Equiv.swap 1 2 i))).rep) at h
  rw [Equiv.swap_apply_self] at h
  exact ⟨(E.functor.mapIso (P.basis.repIso P.generates i)).symm ≪≫ h.some ≪≫
    Q.basis.repIso Q.generates i⟩

/-- The given simple objects, in the order unit, sign and plane. -/
def Marking.labels (Q : Marking C) := (Equiv.swap 1 2).trans Q.indices

/-- Normalization preserves the given objects and recovers the parameter
from a single coefficient of any unital trivalent basis. -/
theorem Presentation.of_basis (P : Realization ℂ C N) (ε : 𝟙_ C ≅ P.X 0)
    (u : P.IsUnital 0 ε) (p : P.Generates) :
    ∃ R : Presentation C, R.basis.X = P.X ∧ (R.parameter : ℂ) = phase P.fSymbol := by
  have coh : FusionMat.Coherent N P.fSymbol P.fSymbolInv 0 :=
    ⟨P.fSymbol_supported, P.fSymbol_pentagon, P.fSymbol_isInverse, P.fSymbol_normalized u,
      unit_left, unit_right⟩
  obtain ⟨hz,g,hg,v⟩ := normalForm coh
  exact ⟨⟨P.rescale g,ε,u.rescale P hg,p.rescale g,⟨_,hz⟩,
    (P.rescale_fSymbol g).trans v⟩,rfl,rfl⟩

/-- Every categorification of the row admits normal trivalent bases,
with the objects specified in the original category. -/
theorem Marking.exists_presentation (Q : Marking C) :
    ∃ P : Presentation C, P.basis.X = fun a => (Q.labels a).rep := by
  have t (a b c) : fusionMultiplicity ℂ (Q.labels a).rep (Q.labels b).rep (Q.labels c).rep =
      if N a b c then 1 else 0 := by
    change categoryTable ℂ Q.indices (Equiv.swap 1 2 a) (Equiv.swap 1 2 b) (Equiv.swap 1 2 c) = _
    rw [Q.table, row]
  obtain ⟨P, ε, u, p, obj⟩ := Realization.of_numbering (k := ℂ) Q.labels 0
    Q.indices_unit unit_left unit_right t
  obtain ⟨R,e,_⟩ := Presentation.of_basis P ε u p
  exact ⟨R,e.trans obj⟩

def Marking.presentation (Q : Marking C) := Q.exists_presentation.choose

theorem Marking.objects (Q : Marking C) (a : Fin 3) :
    Q.presentation.basis.X a = (Q.labels a).rep :=
  congrFun Q.exists_presentation.choose_spec a

end CatLib.RepS3
