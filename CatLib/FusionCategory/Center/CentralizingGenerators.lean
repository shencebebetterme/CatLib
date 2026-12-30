/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-30 07:37:33 +08:00
-/
module

public import CatLib.FusionCategory.Grading.FaithfulSimple
public import CatLib.FusionCategory.Center.DominantPair

/-! # Tensor generators in centralizing objects

The two central restrictions only need to contain a common tensor
generator. The generator need not be simple. This generalizes the
exceptional-simple argument in NearIntegral.CentralizingObjects.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsTensorGenerator
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts FusionCategory.center
  BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 4096
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] {ρ : C}
    (h : IsTensorGenerator ρ)
include h

omit [Fintype (SimpleClass C)] in
theorem dominant_of_occurs (E : ClosedSimpleClasses k (Center C)) {X : Center C}
    (hx : E.property X) (f : ρ ⟶ X.1) [Mono f] :
    IsDominant (E.property.ι ⋙ Center.forget C) := by
  let := SimpleClass.fintype k (Center C)
  let := E.fusionCategory
  let F := E.property.ι ⋙ Center.forget C
  let P := subquotientImage F
  have t := subquotientImage.isTensorSubcategory k F
  have base : P ρ := ⟨⟨X,hx⟩,ρ,f,𝟙 _,inferInstanceAs (Mono f),inferInstance⟩
  intro V
  have all : tensorSerreClosure (fun Y => Y = ρ) V := by
    rw [show tensorSerreClosure (fun Y => Y = ρ) = ⊤ from h]
    trivial
  exact all P t (t.serre k) (by rintro _ rfl; exact base)

variable {X Y : Center C} (f : ρ ⟶ X.1) [Mono f] (g : ρ ⟶ Y.1) [Mono g]
include f g

/-- Commuting central objects over the generator give two
dominant restrictions, and hence a braiding on C. -/
theorem braiding_of_centralizes (cen : Centralizes X Y) :
    Nonempty (BraidedCategory C) := by
  let := SimpleClass.fintype k (Center C)
  let E := centralizerClasses k (fun Z => Z = Y)
  have hx : E.property X := by
    unfold E
    rw [centralizerClasses_property]
    rintro _ rfl
    exact cen
  have hy : E.centralizer.property Y := by
    rw [ClosedSimpleClasses.centralizer,centralizerClasses_property]
    intro Z hz
    change (centralizerClasses k (fun Z => Z = Y)).property Z at hz
    rw [centralizerClasses_property] at hz
    exact (hz Y rfl).symm
  exact ⟨(section_of_dominant_pair E (h.dominant_of_occurs E hx f)
    (h.dominant_of_occurs _ hy g)).braiding⟩

end CatLib.IsTensorGenerator
