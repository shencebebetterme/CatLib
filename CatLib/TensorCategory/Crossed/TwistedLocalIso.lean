/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 06:05:34 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.TwistedLocalCrossing
public import CatLib.FusionCategory.LagrangianMorphisms

/-! # Invertibility of the twisted-local module crossing

Twisting scalars preserves the carrier of a module, hence its Frobenius–Perron
dimension. The epimorphism descended from the braiding is therefore an isomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.GaloisAlgebra
open CategoryTheory MonoidalCategory RightModules Limits
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C G : Type*} [Group G] [Category* C]
    [FusionCategory k C] [BraidedCategory C] (A : Mon C)
    (et : IsConnectedEtaleAlgebraObject k A.X) (ρ : G →* End A) (g : G)

/-- Twisting the action of a connected étale algebra leaves module dimension unchanged. -/
theorem fusionFPDim_twist (N : RightModules A.X) :
    letI := fusion k A.X et
    fusionFPDim k ((twist A ρ g).obj N) = fusionFPDim k N := by
  let := et.1.1
  let := rigid k A.X et.1.2
  let := fusion k A.X et
  apply mul_left_cancel₀ (fusionFPDim_pos_of_nonzero k A.X et.not_isZero).ne'
  exact (fpDim_carrier k A.X et ((twist A ρ g).obj N)).symm.trans (fpDim_carrier k A.X et N)

/-- The crossed isomorphism `M ⊗_A N ≅ T_g(N) ⊗_A M` for a module satisfying
the twisted-locality equation. The second module is arbitrary. -/
def twistedCrossingIso (M N : RightModules A.X) (loc : IsTwistedLocal A ρ g M) :
    letI := et.1.1
    M ⊗ N ≅ (twist A ρ g).obj N ⊗ M := by
  let := et.1.1
  let := rigid k A.X et.1.2
  let := fusion k A.X et
  let f := twistedCrossing A ρ g M N loc
  have : IsIso f := isIso_of_epi_of_fusionFPDim k f (by
    rw [fusionFPDim_tensor, fusionFPDim_tensor, fusionFPDim_twist k A et, mul_comm])
  exact asIso f

/-- The isomorphism is determined by the ambient braiding on representatives. -/
@[reassoc] theorem quotient_twistedCrossingIso (M N : RightModules A.X) (loc : IsTwistedLocal A ρ g M) :
    letI := et.1.1
    tensorQuotient M N ≫ (twistedCrossingIso k A et ρ g M N loc).hom.f =
      (β_ M.A N.A).hom ≫ tensorQuotient ((twist A ρ g).obj N) M := by
  let := et.1.1
  exact quotient_twistedCrossing A ρ g M N loc

end CatLib.GaloisAlgebra
