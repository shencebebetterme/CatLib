/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:56:34 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.TwistedLocalDescent
public import CatLib.TensorCategory.Deequivariantization.BraidedFusion

/-! # The crossed structure on de-equivariantization (EGNO 8.24.3)

For an arbitrary fully faithful braided tensor functor from Rep(G), the
right modules over the image of the function algebra acquire the
twisted-local grading and crossed braiding. Under gauging the canonical
equivariant free-module equivalence is braided. In particular the
subcategory need not lie in the Müger center.
-/

@[expose] public section
noncomputable section
namespace CatLib.Deequivariantization

open CategoryTheory MonoidalCategory BraidedCategory RightModules FiniteGroupRepresentations
open GaloisAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Fintype G] {C : Type*}
    [Category* C] [FusionCategory k C] [BraidedCategory C]
    (F : FDRep k G ⥤ C) [F.Braided] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]

local notation "A" => algebra F
local notation "D" => Modules F
local notation "ρ" => mapAction F (functionAlgebra k G) (rightTranslation k G)

/-- Tannakian de-equivariantization and braided recovery by the canonical
descent equivalence. The degree and each homogeneous crossing are specified. -/
theorem exists_crossed_recovery :
    let et := functionAlgebra_connectedEtale F
    letI := et.1.1
    letI := fusion k (A).X et
    letI := SimpleClass.fintype k D
    letI : CentralMonObj (A).X := braidedCentralMonObj A
    letI : IsCentralAction A ρ := ⟨fun g X => braiding_naturality_left (actHom A ρ g) X⟩
    letI := action F
    letI : RigidCategory D := (fusion k (A).X et).rigid
    letI : TensorGroupAction k G D := GaloisAlgebra.tensorAction k A ρ
    letI : NeZero (Fintype.card G : k) := ⟨card_ne_zero_of_fullyFaithful F⟩
    ∃ (γ : FusionGrading k D G) (b : CrossedBraiding γ),
      (∀ g M, γ.component k D g M ↔ IsTwistedLocal A ρ g M) ∧
      (∀ g M N (m : γ.component k D g M), tensorQuotient M N ≫ (b.cross m N).hom.f =
        (β_ M.A N.A).hom ≫ tensorQuotient ((twist A ρ g).obj N) M) ∧
      letI := b.gauging
      Nonempty (recovery F).functor.Braided := by
  let et := functionAlgebra_connectedEtale F
  let := et.1.1
  let := fusion k (A).X et
  let := SimpleClass.fintype k D
  let : CentralMonObj (A).X := braidedCentralMonObj A
  let : IsCentralAction A ρ := ⟨fun g X => braiding_naturality_left (actHom A ρ g) X⟩
  let := action F
  let : RigidCategory D := (fusion k (A).X et).rigid
  let : TensorGroupAction k G D := GaloisAlgebra.tensorAction k A ρ
  let : NeZero (Fintype.card G : k) := ⟨card_ne_zero_of_fullyFaithful F⟩
  let : IsIso (canonicalMap (functionAlgebra k G) (rightTranslation k G)) :=
    functionAlgebra_galois k G
  let := isIso_canonicalMap_map F (functionAlgebra k G) (rightTranslation k G)
  obtain ⟨γ,b,components,crossing⟩ :=
    exists_crossedBraiding_of_simple_charges k A et ρ
      (fun i => existsUnique_twistedLocal A ρ et.1.2 i.rep)
  refine ⟨γ,b,components,crossing,?_⟩
  let := b.gauging
  exact ⟨{ toMonoidal := comparisonMonoidal A ρ
           braided := comparison_braided_of_quotient k A et ρ b crossing }⟩

end CatLib.Deequivariantization
