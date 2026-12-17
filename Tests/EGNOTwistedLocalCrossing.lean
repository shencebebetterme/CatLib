/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 06:11:43 +08:00
-/
import CatLib.TensorCategory.Crossed.TwistedLocalIso
import CatLib.TensorCategory.Crossed.TwistedLocalGrading

open CategoryTheory CatLib MonoidalCategory GaloisAlgebra
noncomputable section
variable {k G C : Type*} [Field k] [IsAlgClosed k] [Group G] [Category* C] [FusionCategory k C]
    [BraidedCategory C] (A : Mon C) (h : IsConnectedEtaleAlgebraObject k A.X) (ρ : G →* End A)
    (g : G) (M N : RightModules A.X)

example (m : IsTwistedLocal A ρ g M) :
    letI := h.1.1
    M ⊗ N ≅ (twist A ρ g).obj N ⊗ M := twistedCrossingIso k A h ρ g M N m

#print axioms GaloisAlgebra.quotient_twistedCrossingIso
#print axioms GaloisAlgebra.twistedCrossing_natural
#print axioms GaloisAlgebra.isTwistedLocal_twist
#print axioms GaloisAlgebra.isTwistedLocal_tensor
#print axioms GaloisAlgebra.exists_twistedLocalGrading
