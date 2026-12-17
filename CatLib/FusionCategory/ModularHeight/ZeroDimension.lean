/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 19:15:15 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.Modules

/-! # The vacuum of a nonspherical module category has zero dimension -/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory FusionCenter TensorIdentityAut
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

/-- The dimension check after Theorem 10.4 of Shen holds for every
ambient ribbon structure. A nonzero dimension would make the unit row
survive the modular test and give a spherical pivot on the boundary. -/
theorem dimension_zero_of_nonspherical {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    (nd : IsMugerNondegenerate C) :
    letI := RightModules.negativeFusion ℂ A h
    ¬ AdmitsSphericalStructure (RightModules A) →
    ∀ r : RibbonStructure C, ribbonTrace ℂ r A (𝟙 A) = 0 := by
  let := SimpleClass.fintype ℂ C
  let := RightModules.negativeFusion ℂ A h
  intro ns r
  by_contra hi
  have tw := (h.ribbonTrace_ne_zero_iff r (𝟙 A) (by simp)).mp hi
  have row : rowSum ℂ r A 1 ≠ 0 := by
    apply (rowSum_ne_zero_iff ℂ r h 1).mpr
    rw [map_one]
    exact tw
  have e := Set.ext_iff.mp (slopeOrders A h r nd) 1
  obtain ⟨p,hp⟩ := e.mpr ⟨1,row,by simp⟩
  change orderOf (pivotalSlope ℂ p) = 1 at hp
  exact ns ⟨p,(isSpherical_iff_slope p).mpr fun i => congrFun (orderOf_eq_one_iff.mp hp) i⟩

end CatLib.ModularHeight
