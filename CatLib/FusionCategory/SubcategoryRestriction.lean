/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-30 11:30:36 +08:00
-/
module

public import CatLib.FusionCategory.BraidedRestriction
public import CatLib.FusionCategory.CentralizerTransport
public import CatLib.FusionCategory.Pointed.InvertibleSubcategory

/-! # Equivalences of fusion subcategories and their centralizers

The maximal pointed subcategory is preserved by every tensor equivalence.
A braided equivalence also restricts to equivalences of the centralizers of
corresponding fusion subcategories.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory ClosedSimpleClasses
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1000000

theorem ClosedSimpleClasses.comap_invertibles (k : Type*) [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    (e : C ≌ D) [e.functor.Monoidal] [e.functor.Linear k] [e.functor.Additive] :
    comapEquivalence k e (invertibles k D) = invertibles k C := by
  apply SetLike.ext
  intro i
  let f := e.functor
  let j := SimpleClass.mapEquivalence f i
  change IsTensorInvertible j.rep ↔ IsTensorInvertible i.rep
  rw [← isTensorInvertible_map_iff f i.rep]
  exact ⟨fun h => h.of_iso (SimpleClass.mapRepIso f i),
    fun h => h.of_iso (SimpleClass.mapRepIso f i).symm⟩

namespace LinearBraidedEquivalence
variable {k : Type*} [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [BraidedFusionCategory k C] [BraidedFusionCategory k D]
  [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
  (e : LinearBraidedEquivalence k C D)
  (S : ClosedSimpleClasses k C) (T : ClosedSimpleClasses k D)
  (h : comapEquivalence k e.equiv T = S)

/-- Restriction to corresponding fusion subcategories. -/
def restrictSubcategory : LinearBraidedEquivalence k S.Category T.Category :=
  e.restrictTo S.property T.property fun X => by
    rw [← comapEquivalence_property k e.equiv,h]

/-- The same ambient equivalence restricts to the Müger centralizers. -/
def restrictCentralizer :
    LinearBraidedEquivalence k S.centralizer.Category T.centralizer.Category :=
  e.restrictSubcategory S.centralizer T.centralizer (by
    rw [← centralizer_comapEquivalence,h])

/-- Restriction to the maximal pointed subcategories. -/
def pointedPart :
    LinearBraidedEquivalence k (invertibles k C).Category (invertibles k D).Category :=
  e.restrictSubcategory _ _ (comap_invertibles k e.equiv)

/-- Restriction to the subcategories centralizing every invertible object. -/
def pointedCentralizer :
    LinearBraidedEquivalence k (invertibles k C).centralizer.Category
      (invertibles k D).centralizer.Category :=
  e.restrictCentralizer _ _ (comap_invertibles k e.equiv)

end LinearBraidedEquivalence
end CatLib
