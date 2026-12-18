/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:22:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SquarePath

/-! # Paths restrict to any full fusion subcategory containing their start -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DeligneExchange
open CategoryTheory MonoidalCategory FusionCenter BalancedCover Tower IntrinsicSphericalization
open scoped Classical CatLib.BalancedCover.Cover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
attribute [local instance] ClosedSimpleClasses.fusionCategory
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "N" => fusionMultiplicity ℂ
variable {t : ℂ} {x y : SimpleClass C}

theorem Persistent.restrict (path : Persistent t x) (S : ClosedSimpleClasses ℂ C)
    [Fintype (SimpleClass S.Category)] {z : SimpleClass S.Category}
    (iso : S.property.ι.obj z.rep ≅ x.rep) : Persistent t z := by
  intro n
  have h := path n
  clear path
  induction h generalizing z with
  | zero => exact .zero _
  | @step i j _ hit sd norm rest ih =>
    let F : S.Category ⥤ C := S.property.ι
    have eq : (S.simpleEquiv z).val = i := by
      let e : (S.simpleEquiv z).val.rep ≅ i.rep := S.underlyingRepIso z ≪≫ iso
      simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨e⟩
    have mem : S.mem i := eq ▸ (S.simpleEquiv z).property
    have mj : S.mem j := (closed_labels S).mul mem mem ((Perron.occurs ..).mpr
      (Nat.cast_ne_zero.mpr hit))
    obtain ⟨u,hu⟩ := S.simpleEquiv.surjective ⟨j,mj⟩
    let e : F.obj u.rep ≅ j.rep := by
      have a := S.underlyingRepIso u
      rw [hu] at a
      exact a.symm
    refine .step (y := u) ?_ ⟨F.preimageIso (e ≪≫ sd.some ≪≫ dualIso e ≪≫
      PivotalTransport.dualComparison F u.rep)⟩ ?_ (ih e)
    · rw [S.multiplicity,eq,hu]
      exact hit
    let : Simple (F.obj u.rep) := S.simple_underlying u.rep
    let v := BalancedCover.comparison.app (F.obj u.rep)
    rw [← squaredNormOfIso_map ℂ F (simpleDoubleDualIso ℂ u) v,
      squaredNormOfIso_congr ℂ e v (simpleDoubleDualIso ℂ j)]
    exact norm

end CatLib.Frobenius.DeligneExchange
