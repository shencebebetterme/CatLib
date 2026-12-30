/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:16:23 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.BraidedFusion
public import CatLib.TensorCategory.Deequivariantization.CentralFree
public import CatLib.TensorCategory.Condensation.AlgebraIso

/-! # Symmetry on modules with a prescribed central algebra

The central structure on the algebra specifies a fixed tensor product
of modules. If it agrees with an ambient symmetry, the symmetry descends
to this tensor product and makes the given free functor braided.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits Category
open Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

section
variable {C : Type*} [Category* C] [MonoidalCategory C]

theorem CentralMonObj.ext_half {A : C} [MonObj A] {c d : CentralMonObj A}
    (e : ∀ X : C, (c.half.β X).hom = (d.half.β X).hom) : c = d := by
  have h : c.half.β = d.half.β := funext fun X => Iso.ext (e X)
  have h' : c.half = d.half := by
    generalize c.half = u, d.half = v at h ⊢
    cases u
    cases v
    congr
  cases c
  cases d
  congr

end

namespace RightModules
variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    (A : C) [MonObj A] [IsCommMonObj A] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

theorem symmetry_of_ambient (transparent : ∀ X : C, Centralizes X A)
    (M N : RightModules A) :
    letI := braidedOfTransparent A transparent
    (β_ M N).hom ≫ (β_ N M).hom = 𝟙 _ := by
  let := braidedOfTransparent A transparent
  apply Monad.Algebra.Hom.ext
  apply (cancel_epi (tensorQuotient M N)).mp
  change _ ≫ (β_ M N).hom.f ≫ (β_ N M).hom.f = _ ≫ 𝟙 _
  rw [quotient_braiding_of_transparent_assoc, quotient_braiding_of_transparent,
    ← Category.assoc, SymmetricCategory.symmetry, id_comp, comp_id]

end RightModules

namespace CentralMonObj
variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    (A : Mon C) [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    [c : CentralMonObj A.X]
set_option quotPrecheck false
local notation "Φ" => (rightModuleMonad A.X).free

private theorem descend_aux [IsCommMonObj A.X] (same : c = RightModules.braidedCentralMonObj A) :
    ∃ s : SymmetricCategory (RightModules A.X), ∀ X Y : C,
      μ (Φ) X Y ≫ (Φ).map (β_ X Y).hom =
        (s.braiding ((Φ).obj X) ((Φ).obj Y)).hom ≫ μ (Φ) Y X := by
  subst c
  have tr : ∀ X : C, Centralizes X A.X := fun X => SymmetricCategory.symmetry X _
  let b := RightModules.braidedOfTransparent A.X tr
  let s : SymmetricCategory (RightModules A.X) :=
    { b with symmetry := RightModules.symmetry_of_ambient A.X tr }
  let := RightModules.freeBraidedOfTransparent A.X tr
  exact ⟨s, fun X Y => Functor.LaxBraided.braided (F := (Φ)) X Y⟩

theorem descend_symmetry (same : ∀ X : C, (c.half.β X).hom = (β_ A.X X).hom) :
    ∃ s : SymmetricCategory (RightModules A.X), ∀ X Y : C,
      μ (Φ) X Y ≫ (Φ).map (β_ X Y).hom =
        (s.braiding ((Φ).obj X) ((Φ).obj Y)).hom ≫ μ (Φ) Y X := by
  let : IsCommMonObj A.X := ⟨by rw [← same]; exact c.comm⟩
  exact descend_aux A (ext_half same)

end CentralMonObj
end CatLib
