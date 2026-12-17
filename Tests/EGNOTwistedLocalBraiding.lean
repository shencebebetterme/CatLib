/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 06:22:22 +08:00
-/
import CatLib.TensorCategory.Crossed.TwistedLocalBraiding

open CategoryTheory MonoidalCategory BraidedCategory CatLib RightModules GaloisAlgebra
noncomputable section
variable (k : Type*) [Field k] [IsAlgClosed k] {G C : Type*} [Group G] [Category* C]
    [FusionCategory k C] [BraidedCategory C] (A : Mon C) (et : IsConnectedEtaleAlgebraObject k A.X)
    (ρ : G →* End A)

example (charges : ∀ i : SimpleClass (RightModules A.X), ∃! g : G, IsTwistedLocal A ρ g i.rep) :
    letI := et.1.1
    letI := fusion k A.X et
    letI := SimpleClass.fintype k (RightModules A.X)
    letI : CentralMonObj A.X := braidedCentralMonObj A
    letI : IsCentralAction A ρ := ⟨fun g X => braiding_naturality_left (actHom A ρ g) X⟩
    letI := GaloisAlgebra.action A ρ
    letI : RigidCategory (RightModules A.X) := (fusion k A.X et).rigid
    letI : TensorGroupAction k G (RightModules A.X) := tensorAction k A ρ
    ∃ γ : FusionGrading k (RightModules A.X) G, Nonempty (CrossedBraiding γ) := by
  obtain ⟨γ, b, _⟩ := exists_crossedBraiding_of_simple_charges k A et ρ charges
  exact ⟨γ, ⟨b⟩⟩

#print axioms GaloisAlgebra.twistedCrossing_forward
#print axioms GaloisAlgebra.twistedCrossing_reverse
#print axioms GaloisAlgebra.twistedCrossing_equivariance
#print axioms GaloisAlgebra.twistedCrossing_unit_left
#print axioms GaloisAlgebra.twistedCrossing_unit_right
#print axioms GaloisAlgebra.exists_crossedBraiding_of_simple_charges
