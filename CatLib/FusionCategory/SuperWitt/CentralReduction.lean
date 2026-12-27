/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:58:19 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.ComplementCriterion
public import CatLib.FusionCategory.SuperWitt.Fullness
public import CatLib.FusionCategory.Grading.HallDeequivariantization
public import CatLib.FusionCategory.Symmetric.DeligneConsequences
public import CatLib.CategoryTheory.Monoidal.Centralizer.Image

/-!
# Reducing a large symmetric center

De-equivariantization at a nontrivial Tannakian subcategory of the Müger
center cuts the ambient FP dimension by at least a factor of two.
The induced functor is fully faithful on any slightly degenerate factor.

Part of the construction of representatives in quantum-topology 4934c65,
R0765, copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory ClosedSimpleClasses FiniteGroupRepresentations
open Deequivariantization
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]

/-- A central Tannakian subcategory of order at least two exists whenever
the symmetric center is larger than sVec. -/
theorem exists_transparent_group_of_large_center [Fintype (SimpleClass C)]
    (large : 2 < (⊤ : ClosedSimpleClasses k C).centralizer.fpDim) :
    ∃ (G : Type u) (_ : Group G) (_ : Fintype G), 2 ≤ Nat.card G ∧
      ∃ (F : FDRep k G ⥤ C) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear k)
        (_ : F.Full) (_ : F.Faithful), ∀ V X, Centralizes X (F.obj V) := by
  rw [centralizer,property_top] at large
  let Q := centralizerClasses k (⊤ : ObjectProperty C)
  let := SymmetricFusionCategory.ofExisting k Q.Category
  obtain ⟨D,cat,fus,t,gt,⟨j⟩⟩ :=
    exists_nontrivial_tannakian_of_symmetric_over k (C := Q.Category) large
  obtain ⟨G,group,finite,⟨E⟩⟩ := (isTannakian_iff_exists_fdRep k D).mp t
  let := Fintype.ofFinite G
  let : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let := symmetricFusionStructure k G
  rw [fusionGlobalFPDim_equivalence k E.equiv,FiniteGroupRepresentations.globalFPDim] at gt
  let F := E.symm.equiv.functor ⋙ j.F ⋙ Q.property.ι
  let := j.ff.full
  let := j.ff.faithful
  refine ⟨G,group,inferInstance,?_,F,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,?_⟩
  · exact_mod_cast (show (1:ℝ) < Nat.card G from gt)
  intro V X
  have h := (j.F.obj (E.symm.equiv.functor.obj V)).property
  change (centralizerClasses k (⊤ : ObjectProperty C)).property (F.obj V) at h
  rw [centralizerClasses_property] at h
  exact (h X True.intro).symm

/-- De-equivariantization reduces FP dimension without changing the
slightly degenerate subcategories of interest. -/
theorem exists_braided_quotient_of_large_center [Fintype (SimpleClass C)]
    (large : 2 < (⊤ : ClosedSimpleClasses k C).centralizer.fpDim) :
    ∃ (D : Type (u+1)) (_ : Category.{u} D) (_ : BraidedFusionCategory k D)
      (J : C ⥤ D) (_ : J.Braided) (_ : J.Additive) (_ : J.Linear k),
      fusionGlobalFPDim (C := D) k * 2 ≤ fusionGlobalFPDim (C := C) k := by
  obtain ⟨G,g,fg,gt,F,b,a,l,v,w,t⟩ := exists_transparent_group_of_large_center large
  let := braidedFusion F t
  let := (functionAlgebra_connectedEtale F).1.1
  let := RightModules.braidedOfTransparent (algebra F).X (t (functionAlgebra k G).X)
  let J := (rightModuleMonad (algebra F).X).free
  let : J.Braided := RightModules.freeBraidedOfTransparent (algebra F).X
    (t (functionAlgebra k G).X)
  refine ⟨Modules F,inferInstance,inferInstance,J,inferInstance,inferInstance,inferInstance,?_⟩
  have pos := (one_le_fusionGlobalFPDim k (Modules F)).trans' zero_le_one
  have eq := (eq_div_iff (Nat.cast_ne_zero.mpr Nat.card_pos.ne')).mp (dim_modules F t)
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast gt : (2:ℝ) ≤ Nat.card G) pos).trans_eq eq

end CatLib
