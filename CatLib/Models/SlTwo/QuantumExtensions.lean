/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:51:29 +08:00
-/
module

public import CatLib.Models.SlTwo.PrincipalQuotient
public import CatLib.Models.SlTwo.ExtensionClasses
public import CatLib.FusionCategory.CondensableTransport
public import CatLib.Classification.InvariantEquivalence
public import CatLib.CategoryTheory.Linear.BraidedGenerators

/-! # Connected étale algebras in the tilting quotient

At a positive level we pull the SU(2) braiding back along the strong
monoidal Weyl equivalence. The results here concern this induced
braiding. Identifying it with a particular R-matrix is a separate
question.

The number of simple right modules classifies connected étale algebras
up to isomorphism. At level twenty-eight we transport the exceptional
algebra itself and compute its multiplicities in the Weyl basis.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2.Weyl.Principal
open CategoryTheory MonoidalCategory SlTwo
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section
variable (ℓ : ℕ) [NeZero ℓ]
local notation "Q" => Tilting.Quotient (principal ℓ)
local notation "E" => su2 (principal_primitive ℓ)

/-- The braiding induced by the strong monoidal Weyl equivalence. -/
scoped instance braiding : BraidedCategory Q :=
  BraidedCategory.ofFullyFaithful (E).functor

/-- The Weyl comparison for the induced braiding. -/
def braidedEquivalence : LinearBraidedEquivalence ℂ Q (SU2 ℓ) where
  equiv := E
  braided := TensorGenerators.pullBraided (E).functor
  additive := inferInstanceAs (generators (principal_primitive ℓ)).comparison.functor.Additive
  linear := linear ℓ

/-- The ADE ranks parametrize algebra isomorphism classes in the quotient. -/
def extensionClassesEquiv : CondensableAlgebraClass ℂ Q ≃ {r // SU2.IsExtensionRank ℓ r} :=
  (braidedEquivalence ℓ).condensableClasses.toEquiv.trans (SU2.extensionClassesEquiv ℓ)

@[simp] theorem extensionClassesEquiv_of {A : Q} [MonObj A]
    (ha : IsConnectedEtaleAlgebraObject ℂ A) :
    (extensionClassesEquiv ℓ (CondensableAlgebraClass.of ha)).val =
      Nat.card (SimpleClass (RightModules A)) :=
  (braidedEquivalence ℓ).rightModuleRank A

theorem extension_classifiedBy_rank :
    ClassifiedBy (isIsomorphicSetoid (condensableAlgebras ℂ Q).FullSubcategory)
      (fun A => Nat.card (SimpleClass (RightModules A.obj.X))) (SU2.IsExtensionRank ℓ) :=
  ClassifiedBy.ofEquiv (extensionClassesEquiv ℓ) fun A =>
    extensionClassesEquiv_of ℓ (A := A.obj.X) A.property

/-- For connected étale algebras the rank detects algebra isomorphism. -/
theorem mon_iso_iff_module_rank {A B : Mon Q}
    (ha : IsConnectedEtaleAlgebraObject ℂ A.X) (hb : IsConnectedEtaleAlgebraObject ℂ B.X) :
    Nonempty (A ≅ B) ↔
      Nat.card (SimpleClass (RightModules A.X)) = Nat.card (SimpleClass (RightModules B.X)) :=
  (CondensableAlgebraClass.of_eq_of_iff ha hb).symm.trans
    ((extension_classifiedBy_rank ℓ).classOf_eq_iff ⟨A,ha⟩ ⟨B,hb⟩)

end

namespace E8

local notation "T" => braidedEquivalence 28

/-- The level twenty-eight exceptional algebra in the quantum trace quotient. -/
def algebra : Mon (Tilting.Quotient (principal 28)) :=
  (T).symm.equiv.functor.mapMon.obj SU2.E8.algebra

theorem etale : IsConnectedEtaleAlgebraObject ℂ algebra.X :=
  SU2.E8.etale.map (T).symm.equiv.functor (T).symm.equiv.fullyFaithfulFunctor

theorem rank : Nat.card (SimpleClass (RightModules algebra.X)) = 8 :=
  ((T).symm.rightModuleRank SU2.E8.algebra.X).trans SU2.E8.rank

theorem mult (i : SlTwo.Weight 28) :
    Module.finrank ℂ (simpleObject (principal_primitive 28) i ⟶ algebra.X) =
      if i.val ∈ ({0,10,18,28} : Finset ℕ) then 1 else 0 := by
  let e := (T).equiv
  let f := LinearEquiv.ofBijective
    (e.functor.mapLinearMap ℂ (X := simpleObject (principal_primitive 28) i) (Y := algebra.X))
    e.fullyFaithfulFunctor.homEquiv.bijective
  exact (f.trans (Linear.homCongr ℂ (lineIso (principal_primitive 28) i)
    (e.counitIso.app SU2.E8.algebra.X))).finrank_eq.trans (SU2.E8.mult i)

end E8
end CatLib.QuantumSL2.Weyl.Principal
