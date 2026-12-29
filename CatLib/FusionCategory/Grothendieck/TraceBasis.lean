/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:29:00 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.TableRingEquiv
public import CatLib.FusionRing.FusionSupport
public import CatLib.FusionRing.TraceBasis

/-! # The unit pairing in the simple basis of the Grothendieck ring -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)]

theorem simpleBasis_mul_coeff (i j l : SimpleClass C) :
    (simpleBasis k).repr (simpleBasis k i * simpleBasis k j) l =
      (fusionMultiplicity k i.rep j.rep l.rep : ℤ) := by
  rw [simpleBasis_apply,simpleBasis_apply,← GrothendieckRing.of_tensor,
    GrothendieckRing.of_eq_sum_simples k]
  simp only [← simpleBasis_apply k,map_sum,map_smul,Finsupp.finsetSum_apply,
    Finsupp.smul_apply,Module.Basis.repr_self_apply,smul_eq_mul]
  simp [mul_ite]
  rfl

theorem fusionMultiplicity_dual (i j l : SimpleClass C) :
    fusionMultiplicity k (fusionDualClass k j).rep (fusionDualClass k i).rep
        (fusionDualClass k l).rep =
      fusionMultiplicity k i.rep j.rep l.rep := by
  apply Int.ofNat_inj.mp
  rw [← fusionClassBasis_mul_coeff,← fusionClassBasis_mul_coeff]
  exact (fusionBasedRingData k).coeff_dual i j l

variable (C) in
def simpleTraceBasis : IntegralTraceBasis (SimpleClass C) (GrothendieckRing C) where
  basis := simpleBasis k
  unit := fusionUnitClass k
  dual := fusionDualClass k
  invol := fusionDualClass_involutive k
  one := by rw [simpleBasis_apply,GrothendieckRing.of_iso (fusionUnitClassRepIso k),
    GrothendieckRing.of_unit]
  pair i j := by
    rw [simpleBasis_mul_coeff,fusionMultiplicity_unit,fusionDualClass_involutive k]

end CatLib
