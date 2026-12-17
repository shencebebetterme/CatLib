/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:22:04 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.Sums
public import Mathlib.CategoryTheory.Monoidal.Transport

/-! # Tensor coordinates on the level-two trace quotient

The coordinates of a module are its multiplicity spaces at the
three alcove modules. A homogeneous basis is realized by a direct
sum of these modules. The tensor structure is given in these coordinates
by the truncated tensor product and the quantum change of path bases.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo.Summand
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)
local notation "D" => generators hq
local notation "M" => SchurGenerators.multiplicities (generators hq)

/-- The multiplicity functor realizes every finite graded space. -/
theorem essentiallySurjective : (M).EssSurj where
  mem_essImage X := by
    let := Fintype.ofFinite (GradedVec.BasisIndex k X)
    let e := (Fintype.equivFin (GradedVec.BasisIndex k X)).symm
    let a := fun i => weight (e i).1
    let F := project hq ⋙ (M)
    let b := SumBasis.bicone a hq
    let t := isBilimitOfPreserves F (SumBasis.isBilimit a hq)
    let u := IsLimit.conePointUniqueUpToIso t.isLimit
      (biproduct.isLimit (fun i => F.obj (alcove hq (a i))))
    exact ⟨(project hq).obj b.pt, ⟨u ≪≫ biproduct.mapIso
      (fun i => (D).generatorIso (e i).1) ≪≫ (GradedVec.homogeneousBasisIso k X e).symm⟩⟩

/-- The comparison is fully faithful on the quotient itself. -/
def comparison : Quotient hq ≌ Reduced hq := by
  letI := (D).fullyFaithful.full
  letI := (D).fullyFaithful.faithful
  letI := essentiallySurjective hq
  letI : (M).IsEquivalence := {}
  exact (M).asEquivalence

instance : (comparison hq).functor.Additive :=
  inferInstanceAs (M).Additive

instance : (comparison hq).functor.Linear k :=
  inferInstanceAs ((M).Linear k)

def comparisonSimple (i : TambaraYamagami.Label (ZMod 2)) :
    (comparison hq).functor.obj (simpleObject hq i) ≅
      (GradedVec.line k i : Reduced hq) :=
  (D).generatorIso i

/-- The truncated tensor product on the quantum trace quotient. -/
instance tensorStructure : MonoidalCategory (Quotient hq) :=
  Monoidal.transport (comparison hq).symm

instance : (comparison hq).inverse.Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported (comparison hq).symm).functor.Monoidal

instance : (comparison hq).functor.Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported (comparison hq).symm).inverse.Monoidal

end CatLib.VerlindeTwo.Summand
