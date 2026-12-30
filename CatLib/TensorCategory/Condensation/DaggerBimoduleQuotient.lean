/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:07:29 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.DaggerBimodule
public import CatLib.TensorCategory.Condensation.TensorQuotient
public import CatLib.TensorCategory.Bimodule.Free
public import CatLib.TensorCategory.Bimodule.ChangeObject
public import CatLib.TensorCategory.Unitary.CoisometricTensorator
public import CatLib.CategoryTheory.Dagger.OrthogonalSplitting

/-! # Coisometric presentations of bimodules

Normalize the epimorphism onto a bimodule in the ambient C*-category and
transport both actions along the resulting automorphism. The two outer
actions descend as coisometries. This works for free presentations and
for the balanced tensor product, without choosing splittings of projections.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonObj Limits UnitaryMonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace IsNormalizedQSystem
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]
  [MonoidalCategory C] [MonoidalPreadditive C] [UnitaryMonoidalCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] {A : C} [MonObj A] (h : IsNormalizedQSystem A)
local notation "B" => Mon.mk A
local notation "DM" => h.daggerBimodule.FullSubcategory

/-- Normalize a presentation intertwining two coisometric actions. -/
theorem exists_coisometric_bimodule {X : C} (a : A ⊗ X ⟶ X) (b : X ⊗ A ⟶ X)
    (ca : IsCoisometry a) (cb : IsCoisometry b) (M : Bimod (B) (B)) (q : X ⟶ M.X) [Epi q]
    (l : A ◁ q ≫ M.actLeft = a ≫ q) (r : q ▷ A ≫ M.actRight = b ≫ q) :
    ∃ (P : DM) (e : M ≅ P.obj), IsCoisometry (q ≫ e.hom.hom) := by
  obtain ⟨w, hw⟩ := CStarCategory.exists_coisometric_epi q
  let N := Bimodule.ofIso M w
  let e : M ≅ N := Bimodule.isoOfChange M w
  have co : IsCoisometry (q ≫ e.hom.hom) := hw
  have cn : h.daggerBimodule N := by
    rw [h.daggerBimodule_iff]
    constructor
    · apply (co.whiskerLeft A).of_comp
      rw [whiskerLeft_comp, Category.assoc, ← e.hom.left_act_hom, ← Category.assoc,
        l, Category.assoc]
      exact ca.comp co
    · apply (co.whiskerRight A).of_comp
      rw [comp_whiskerRight, Category.assoc, ← e.hom.right_act_hom, ← Category.assoc,
        r, Category.assoc]
      exact cb.comp co
  exact ⟨⟨N, cn⟩, e, co⟩

/-- Free bimodules give coisometric presentations of all bimodules up to isomorphism. -/
instance daggerBimoduleEquivalence : h.daggerBimodule.ι.IsEquivalence where
  essSurj := ⟨fun M => by
    let f : Bimod.free (B) (B) M.X ⟶ M := Bimod.freeLift (𝟙 M.X)
    let : IsSplitEpi f.hom := IsSplitEpi.mk'
      ⟨Bimod.freeUnit (B) (B) M.X, Bimod.freeUnit_freeLift_hom (M := M) (𝟙 M.X)⟩
    have mul : IsCoisometry (μ[A]) := h.special
    obtain ⟨P, e, _⟩ := h.exists_coisometric_bimodule
      (Bimod.free (B) (B) M.X).actLeft (Bimod.free (B) (B) M.X).actRight
      ((associator_unitary A A (M.X ⊗ A)).symm.coisometry.comp (mul.whiskerRight _))
      ((associator_unitary A (M.X ⊗ A) A).coisometry.comp
        (((associator_unitary M.X A A).coisometry.comp (mul.whiskerLeft _)).whiskerLeft _))
      M f.hom f.left_act_hom.symm f.right_act_hom.symm
    exact ⟨P, ⟨e.symm⟩⟩⟩

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- A dagger representative of the balanced tensor product with coisometric quotient. -/
theorem exists_coisometric_bimodule_tensor (M N : DM) :
    ∃ (P : DM) (e : M.obj ⊗ N.obj ≅ P.obj),
      IsCoisometry (bimoduleTensorQuotient (B) M.obj N.obj ≫ e.hom.hom) := by
  apply h.exists_coisometric_bimodule
    ((α_ A M.obj.X N.obj.X).inv ≫ M.obj.actLeft ▷ N.obj.X)
    ((α_ M.obj.X N.obj.X A).hom ≫ M.obj.X ◁ N.obj.actRight)
  · exact (associator_unitary _ _ _).symm.coisometry.comp
      (((h.daggerBimodule_iff _).mp M.property).1.whiskerRight _)
  · exact (associator_unitary _ _ _).coisometry.comp
      (((h.daggerBimodule_iff _).mp N.property).2.whiskerLeft _)
  · rw [Category.assoc]
    exact Bimod.TensorBimod.whiskerLeft_π_actLeft M.obj N.obj
  · rw [Category.assoc]
    exact Bimod.TensorBimod.π_tensor_id_actRight M.obj N.obj

end IsNormalizedQSystem
end CatLib
