/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:53:23 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.TypeOne
public import CatLib.HopfAlgebra.Quantum.WeylConjugation
public import CatLib.Modular.WZW.AlcoveRepresentation
public import CatLib.Modular.WZW.Spherical
public import CatLib.TensorCategory.Pivotal.Restriction

/-! # The type-one WZW tensor category

All alcove modules lie in the spherical, abelian tensor category with
prescribed toral characters. They remain distinct simples on forgetting
their grading. The inclusion preserves both categorical traces.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory MonoidalCategory QuantumGroup.Lusztig
set_option backward.isDefEq.respectTransparency false

namespace DynkinType
variable (t : DynkinType) (k : ℕ)

/-- The type-one full subcategory, imposing the integral toral character. -/
abbrev TypeOneModules := TypeOne (t.quantumDatum k)

abbrev typeOneTensorCategory : TensorCategory ℂ (t.TypeOneModules k) :=
  TypeOne.tensorCategory (t.quantumDatum k)

/-- The pivot induced by the full embedding in the graded representation category. -/
def typeOnePivotal : PivotalStructure (t.TypeOneModules k) :=
  (t.weightPivotal k).restrict (typeOne (t.quantumDatum k)).ι

theorem typeOneTraceSpherical : (t.typeOnePivotal k).IsTraceSpherical :=
  (t.weightPivotal_isTraceSpherical k).restrict (typeOne (t.quantumDatum k)).ι

abbrev typeOneSphericalCategory : SphericalCategory (t.TypeOneModules k) where
  pivotal := t.typeOnePivotal k
  traceSpherical := t.typeOneTraceSpherical k

theorem typeOneTrace {X : t.TypeOneModules k} (f : X ⟶ X) :
    ((t.typeOnePivotal k).leftTrace f).hom = (t.weightPivotal k).leftTrace f.hom := by
  have h := (t.weightPivotal k).restrict_leftTrace (typeOne (t.quantumDatum k)).ι f
  change _ = 𝟙 _ ≫ ((t.typeOnePivotal k).leftTrace f).hom ≫ 𝟙 _ at h
  rw [Category.id_comp, Category.comp_id] at h
  exact h.symm

end DynkinType

namespace Weight
variable {t : DynkinType} {k : ℕ} (a : Weight t k)

/-- The linear quantum reflection on the chosen highest module at a simple root. -/
abbrev quantumReflection (i : Fin t.rank) :
    a.alcoveModule.obj.V ≃ₗ[ℂ] a.alcoveModule.obj.V :=
  WeightModule.Weyl.equiv a.alcoveModule i a.alcoveModule_integral

/-- The alcove simple as an object of the type-one tensor category. -/
def integrableModule : t.TypeOneModules k := ⟨a.alcoveModule, a.alcoveModule_integral⟩

instance simple_integrableModule : Simple a.integrableModule := by
  let F := (typeOne (t.quantumDatum k)).ι
  have : Simple (F.obj a.integrableModule) := inferInstanceAs (Simple a.alcoveModule)
  exact F.simple_of_simple_obj _

theorem integrableModule_iso_iff (b : Weight t k) :
    Nonempty (a.integrableModule ≅ b.integrableModule) ↔ a = b := by
  constructor
  · rintro ⟨e⟩
    exact (a.alcoveModule_iso_iff b).mp ⟨(typeOne (t.quantumDatum k)).ι.mapIso e⟩
  · rintro rfl
    exact ⟨Iso.refl _⟩

def integrableClasses (t : DynkinType) (k : ℕ) : Weight t k ↪ SimpleClass (t.TypeOneModules k) where
  toFun a := SimpleClass.of a.integrableModule
  inj' a b e := (a.integrableModule_iso_iff b).mp (SimpleClass.of_eq_iff.mp e)

end Weight
end CatLib.WZW
