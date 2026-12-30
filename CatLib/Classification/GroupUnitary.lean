/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:40:33 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.PointedUnitary
public import CatLib.Models.RankFour.GroupRepresentations
public import CatLib.Models.RankFive.GroupRepresentations
public import CatLib.Models.RepS3.Category
public import CatLib.Classification.Modular.Catalog

/-! # Unitary representation models in ranks two to five

The marked models below use unitary finite group representations.
The pointed rows use the group labellings of the existing catalogue,
and the nonpointed rows use the previously computed character tables.
The seven group rows of rank five include the cyclic and dihedral
realizations of the pointed and Klein Tambara–Yamagami rules.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionTable FiniteGroupRepresentations
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

namespace RankTwo

def parity_unitary : UnitaryRealization.{1,0} (table_laws 0) :=
  abelian_unitary (Multiplicative (ZMod 2)) _ PrimeModularRule.cyclicTwo_labels

end RankTwo

namespace RankThree

def cyclic_unitary : FusionTable.UnitaryRealization.{1,0} (table_laws .pointed) :=
  abelian_unitary (Multiplicative (ZMod 3)) _ PrimeModularRule.cyclicThree_labels

def repS3_unitary : FusionTable.UnitaryRealization.{1,0} (table_laws .repS3) :=
  FiniteGroupRepresentations.unitaryRealization _ RepS3.numbering RepS3.category_table

end RankThree

namespace RankFour

def cyclicFour_unitary : UnitaryRealization.{1,0} Model.cyclicFour.table_laws :=
  abelian_unitary (Multiplicative (ZMod 4)) _ PrimeModularRule.cyclicFour_labels

def kleinFour_unitary : UnitaryRealization.{1,0} Model.kleinFour.table_laws :=
  abelian_unitary (Multiplicative (ZMod 2 × ZMod 2)) _ PrimeModularRule.kleinFour_labels

def repD10_unitary : UnitaryRealization.{1,0} Model.repD10.table_laws :=
  unitaryRealization _ repD10_table.choose repD10_table.choose_spec

def repA4_unitary : UnitaryRealization.{1,0} Model.repA4.table_laws :=
  unitaryRealization _ repA4_table.choose repA4_table.choose_spec

end RankFour

namespace RankFive.IntegralRule

/-- Every integral rule in the braided list, with its chosen group
and the same numbering as its symmetric representation model. -/
def unitary (r : IntegralRule) : UnitaryRealization.{1,0} r.laws :=
  unitaryRealization _ r.group_table.choose r.group_table.choose_spec

theorem unitary_labels (r : IntegralRule) (i : Fin 5) :
    SimpleClass.equivOfEquivalence (UnitaryRep.braidedEquivalence r.group).equiv
      (r.unitary.labels i) = r.ribbon.labels i :=
  FiniteGroupRepresentations.unitary_labels r.laws r.group_table.choose r.group_table.choose_spec i

end RankFive.IntegralRule
end CatLib
