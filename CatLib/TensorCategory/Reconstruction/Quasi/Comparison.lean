/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:36:20 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.ComparisonMaps
public import CatLib.TensorCategory.Reconstruction.Quasi.ComparisonNormalization
public import CatLib.TensorCategory.Reconstruction.Quasi.Equivalence
public import CatLib.HopfAlgebra.QuasiRep.Monoidal

/-! # Monoidal comparison for quasi-bialgebra reconstruction (EGNO 5.12.7)

The associator in the representation category acts by Φ. With this associator,
diagram (5.20) is exactly the coherence condition for the lifted comparison.
The quasi-fiber functor itself need not be monoidal.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    (F : C ⥤ ModuleCat.{w} k) (J : QuasiFiberStructure k F) (hJ : J.IsNormalized)

local notation "Q" => quasiBialgebra k F J hJ
local notation "R" => quasiComparison k F J

/-- With the reconstructed associator, the given tensor and unit comparisons
turn the evaluation functor into a strong monoidal functor. -/
@[instance_reducible] def quasiComparisonMonoidal :
    letI := (Q).monoidalCategory
    (R).Monoidal := by
  letI := (Q).monoidalCategory
  exact Functor.CoreMonoidal.toMonoidal {
    εIso := quasiComparisonUnitIso k F J hJ
    μIso := quasiComparisonTensorIso k F J hJ
    μIso_hom_natural_left := fun f X => by
      apply FiniteModuleRep.hom_ext
      have h := quasiTensorIso_naturality k F J f (𝟙 X)
      rw [F.map_id, tensorHom_id, tensorHom_id] at h
      exact h
    μIso_hom_natural_right := fun X f => by
      apply FiniteModuleRep.hom_ext
      have h := quasiTensorIso_naturality k F J (𝟙 X) f
      rw [F.map_id, id_tensorHom, id_tensorHom] at h
      exact h
    associativity := fun X Y Z =>
      FiniteModuleRep.hom_ext (quasiComparison_associativity k F J hJ X Y Z)
    left_unitality := fun X => FiniteModuleRep.hom_ext (hJ.1 X).symm
    right_unitality := fun X => FiniteModuleRep.hom_ext (hJ.2 X).symm }

/-- The comparison strictly recovers the chosen map on the tensor unit. -/
theorem quasiComparison_ε_hom :
    letI := (Q).monoidalCategory
    letI := quasiComparisonMonoidal k F J hJ
    (ε R).hom = J.unitIso.hom := rfl

/-- The comparison strictly recovers the chosen tensor maps on the fibers. -/
theorem quasiComparison_μ_hom (X Y : C) :
    letI := (Q).monoidalCategory
    letI := quasiComparisonMonoidal k F J hJ
    (μ R X Y).hom = (J.tensorIso.app (X, Y)).hom := rfl

/-- EGNO 5.12.7, reconstruction of a normalized quasi-fiber functor. The
linear monoidal equivalence identifies the underlying vector-space functors
by the identity on each fiber. -/
theorem quasiReconstruction :
    letI := (Q).monoidalCategory
    QuasiFiberEquivalent k F (FiniteModuleRep.forget k (End F)) := by
  let := (Q).monoidalCategory
  let := quasiComparison_isEquivalence k F J
  exact ⟨(R).asEquivalence, quasiComparison_linear k F J,
    ⟨quasiComparisonMonoidal k F J hJ⟩, ⟨Iso.refl F⟩⟩

/-- EGNO 5.12.7 for an arbitrary quasi-fiber structure. Normalization changes
only the chosen comparisons, so the reconstructed equivalence still lies
over the original functor `F`. -/
theorem quasiReconstruction_of_quasiFiber :
    letI := (quasiBialgebra k F J.normalized J.normalized_isNormalized).monoidalCategory
    QuasiFiberEquivalent k F (FiniteModuleRep.forget k (End F)) :=
  quasiReconstruction k F J.normalized J.normalized_isNormalized

end CatLib.FiberEnd
