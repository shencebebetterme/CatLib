/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:52:47 +08:00
-/
import CatLib.TensorCategory.Semisimple.Recognition
import CatLib.TensorCategory.Pivotal.SphericalTrace
import CatLib.FusionCategory.Center.Trace
import CatLib.Modular.MugerCriterion
import CatLib.Modular.VerlindeOver
import CatLib.Modular.DatumOfRibbon
import CatLib.TwoCategory.StateSum.TenJ.Closure
import CatLib.TwoCategory.StateSum.Pointed.Gauss

/-! Check explicit formulations and conventions used in the academic audit. -/

open CategoryTheory MonoidalCategory Limits CatLib FusionCenter
open scoped Classical
namespace AcademicStatements

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]

theorem spherical [MultifusionCategory k C] (p : PivotalStructure C) :
    (∀ ⦃X : C⦄ (f : X ⟶ X), p.leftTrace f = p.rightTrace f) ↔
      ∀ X : C, p.dim X = p.dim Xᘁ :=
  p.isTraceSpherical_iff_isSpherical k

variable [BraidedFusionCategory k C] (r : RibbonStructure C)

theorem muger [CharZero k] : r.IsModular k ↔ ∀ X : C,
    (∀ Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)) ↔
      ∃ n : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin n => 𝟙_ C) := by
  rw [r.isModular_iff_isMugerNondegenerate_over k]
  have center (X : C) : braidedCentralizer (⊤ : ObjectProperty C) X ↔
      ∀ Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
    ⟨fun h Y => h Y trivial, fun h Y _ => h Y⟩
  constructor
  · intro h X
    exact (center X).symm.trans (Iff.of_eq (congrFun h X))
  · intro h
    funext X
    exact propext ((center X).trans (h X))

variable [Fintype (SimpleClass C)]

theorem verlinde (h : r.IsModular k) (i j m : SimpleClass C) :
    (∑ a : SimpleClass C, ribbonSimpleDimensionOver k r a ^ 2) *
      (Module.finrank k (m.rep ⟶ i.rep ⊗ j.rep) : k) =
    ∑ a : SimpleClass C, r.sMatrix k a i * r.sMatrix k a j *
      r.sMatrix k a (fusionDualClass k m) / ribbonSimpleDimensionOver k r a :=
  categorical_verlinde_over k r h i j m

theorem inverseTwist [CharZero k] (h : r.IsModular k) (i : SimpleClass C) :
    (modularDatumOfRibbon k r h).T i = (Vafa.twistUnit k r i)⁻¹ := rfl

#print axioms isMultifusionCategory_iff_finite_semisimple
#print axioms isFusionCategory_iff_multifusion_scalar_unit
#print axioms isFusionCategory_iff_finite_semisimple_simple_unit
#print axioms pivotal_unit_component
#print axioms FusionCenter.twist_tensorUnit
#print axioms spherical
#print axioms muger
#print axioms verlinde
#print axioms inverseTwist

open CatLib.TwoCategory.StateSum
#print axioms Surface.isFusion
#print axioms Surface.fourClosures_iff_spherical_and_cut
#print axioms Surface.evaluate_eq
#print axioms TenJ.Network.actionAt_eq
#print axioms TenJ.Geometry.partition_four_closures
#print axioms Gauss.ordinary_iff
#print axioms Gauss.admits_iff_ordinary

/-- The same tetrahedron in the two lists has zero signed boundary,
even for a chain with no cells. -/
def cancellingCut : Gauss.Cut ([] : Chain (Fin 4)) where
  pos := [id]
  neg := [id]
  balance := List.Perm.refl _

/-- The support condition is necessary. Any nonidentity label on the
extra slots extends to a flat field but fails the ordinary coloring test. -/
theorem unsupported {G : Type*} [Group G] (g : G) (hg : g ≠ 1) :
    Gauss.Admits cancellingCut (fun _ => g) ∧
      ¬ ∃ f : Ordinary ([] : Chain (Fin 4)) G, Gauss.read cancellingCut f.val.val = fun _ => g := by
  constructor
  · exact ⟨fun _ _ => g, by simp [Flat], rfl⟩
  · intro h
    have i : Gauss.Port cancellingCut :=
      ⟨(0,1),id,by simp [cancellingCut],0,rfl,rfl⟩
    exact hg (((Gauss.ordinary_iff cancellingCut _).mp h).2 i (by simp [Edge]))

#print axioms unsupported

end AcademicStatements
