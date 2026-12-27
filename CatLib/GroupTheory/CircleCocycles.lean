/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:15:43 +08:00
-/
module

public import CatLib.GroupTheory.CircleCohomology
public import CatLib.GroupTheory.FourCocycle

/-! # Circle coefficients on scalar cocycles

For ordinary complex coefficients we can dispense with the universe lifts.
The inclusion and phase maps act pointwise on cocycle representatives.
-/

@[expose] public section
noncomputable section
namespace CatLib.CircleCohomology
open CategoryTheory groupCohomology
set_option backward.isDefEq.respectTransparency false
variable (G : Type) [Group G]

def liftIso (A : Type) [CommGroup A] :
    trivialAssociatorCoefficients G A ≅ Rep.trivial (ULift.{0} ℤ) G (ULift.{0} (Additive A)) := by
  let t : Additive A ≃ₗ[ULift.{0} ℤ] ULift.{0} (Additive A) :=
    { AddEquiv.ulift.symm with map_smul' := fun _ _ => rfl }
  exact Rep.mkIso (Representation.Equiv.mk t fun _ => rfl)

variable [Finite G]

/-- The circle comparison with the scalar coefficients used for associators. -/
def scalarEquiv (n : ℕ) :
    groupCohomology (trivialAssociatorCoefficients G Circle) (n+1) ≃+
      groupCohomology (trivialAssociatorCoefficients G ℂˣ) (n+1) :=
  let F := groupCohomology.functor (ULift.{0} ℤ) G (n+1)
  (F.mapIso (liftIso G Circle) ≪≫ iso G n ≪≫
    (F.mapIso (liftIso G ℂˣ)).symm).toLinearEquiv.toAddEquiv

variable {G}

omit [Finite G] in
private theorem map_cycle {A B : Rep.{0} (ULift.{0} ℤ) G} (φ : A ⟶ B) {n : ℕ}
    {f : (Fin n → G) → A} {g : (Fin n → G) → B}
    (hf : inhomogeneousCochains.d A n f = 0) (hg : inhomogeneousCochains.d B n g = 0)
    (h : ∀ p, φ.hom (f p) = g p) :
    groupCohomology.map (MonoidHom.id G) φ n (π A n (cocyclesMk (A := A) f hf)) =
      π B n (cocyclesMk (A := B) g hg) := by
  rw [π_map_apply]
  apply congrArg (π B n)
  apply (ModuleCat.mono_iff_injective (iCocycles B n)).mp inferInstance
  let z := cocyclesMk (A := A) f hf
  have e := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
    (cochainsMap (A := A) (MonoidHom.id G) φ) n) z
  change iCocycles B n (cocyclesMap (MonoidHom.id G) φ n z) =
    (cochainsMap (A := A) (MonoidHom.id G) φ).f n (iCocycles A n z) at e
  rw [e, iCocycles_mk]
  dsimp only [z]
  rw [iCocycles_mk]
  exact funext h

/-- The third-class comparison is inclusion of the values of the associator. -/
theorem scalarEquiv_three {ω : G → G → G → Circle} (h : IsAssociatorCocycle ω) :
    scalarEquiv G 2 h.cohomologyClass = (h.map Circle.toUnits).cohomologyClass := by
  let F := groupCohomology.functor (ULift.{0} ℤ) G 3
  let i := liftIso G Circle
  let j := liftIso G ℂˣ
  change (F.map i.hom ≫ F.map (inclusion G) ≫ F.map j.inv) h.cohomologyClass = _
  rw [← F.map_comp, ← F.map_comp]
  exact map_cycle _ (d₃_zero h) (d₃_zero (h.map Circle.toUnits)) (fun _ => rfl)

/-- The phase of the pentagon defect computes the inverse comparison. -/
theorem scalarEquiv_four {ω : G → G → G → G → ℂˣ} (h : IsFourCocycle ω)
    (p : IsFourCocycle (fun a b c d => circlePhase (ω a b c d))) :
    (scalarEquiv G 3).symm h.cohomologyClass = p.cohomologyClass := by
  let F := groupCohomology.functor (ULift.{0} ℤ) G 4
  let i := liftIso G Circle
  let j := liftIso G ℂˣ
  change (F.map j.hom ≫ F.map (retraction G) ≫ F.map i.inv) h.cohomologyClass = _
  rw [← F.map_comp, ← F.map_comp]
  exact map_cycle _ ((d₄_zero_iff _).mpr h) ((d₄_zero_iff _).mpr p) (fun _ => rfl)

end CatLib.CircleCohomology
