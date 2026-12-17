/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:57:09 +08:00
-/
module

public import CatLib.FusionCategory.Center.HaploidRepresentative
public import CatLib.FusionCategory.Center.InducedLeftCenter

/-! # The Morita criterion via the positive left center and the canonical algebra -/

@[expose] public section
namespace CatLib.FullCenter
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] (A B : Mon C)
  [Simple ((Bimodule.toActionModules A A).obj (Bimod.regular A))]
  [Simple ((Bimodule.toActionModules B B).obj (Bimod.regular B))]

theorem lagrangian_of_simple :
    letI := FusionCategory.center ℂ C
    IsLagrangianAlgebra ℂ (ofFusion ℂ A.X).obj := by
  obtain ⟨_,s,h⟩ := Bimodule.simple_modules A
  exact lagrangian ℂ (ofFusion ℂ A.X) s h

theorem fpDim_of_simple :
    fusionFPDim ℂ (ofFusion ℂ A.X).obj.1 = fusionGlobalFPDim (C := C) ℂ := by
  obtain ⟨_,s,h⟩ := Bimodule.simple_modules A
  exact fpDim_underlying (ofFusion ℂ A.X) s h

variable [BraidedCategory C]
local notation "adj" => FusionCategory.centralInductionAdjunction ℂ C

omit [Simple ((Bimodule.toActionModules A A).obj (Bimod.regular A))] in
/-- Definition 2.6 agrees with the universal full center. -/
theorem leftCenter_iso {L : Mon (Center C)}
    {i : L.X ⟶ (doubledAlgebra (adj) A).X} (h : IsLeftCenter i) :
    Nonempty (L ≅ Mon.mk (ofFusion ℂ A.X).obj) := by
  obtain ⟨_,s,_⟩ := doubled_leftCenter (adj) A (ofFusion ℂ A.X)
  exact h.unique s

/-- Theorem 1.1 for any two left centers of the doubled algebras. -/
theorem morita_iff_leftCenter {L T : Mon (Center C)}
    {i : L.X ⟶ (doubledAlgebra (adj) A).X}
    {j : T.X ⟶ (doubledAlgebra (adj) B).X}
    (h : IsLeftCenter i) (w : IsLeftCenter j) :
    AlgebraMoritaEquivalent A B ↔ Nonempty (L ≅ T) := by
  obtain ⟨s⟩ := leftCenter_iso A h
  obtain ⟨t⟩ := leftCenter_iso B w
  constructor
  · intro m
    obtain ⟨e⟩ := (morita_iff_fullCenter A B).mp m
    exact ⟨s ≪≫ (CommMon.forget₂Mon _).mapIso e ≪≫ t.symm⟩
  · rintro ⟨e⟩
    exact morita_of_underlyingIso A B (ofFusion ℂ A.X) (ofFusion ℂ B.X)
      ((Center.forget C).mapMon.mapIso (s.symm ≪≫ e ≪≫ t))

end CatLib.FullCenter
