/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:42:06 +08:00
-/
module

public import CatLib.FusionCategory.Core.Classification
public import CatLib.FusionCategory.Core.Recovery

/-! # Natale's description of the core -/

@[expose] public section
noncomputable section
namespace CatLib.Deequivariantization
open CategoryTheory MonoidalCategory Limits BraidedCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts FusionGrading.neutralFusionCategory
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
open FusionSeries ClosedSimpleClasses
open RightModules FiniteGroupRepresentations GaloisAlgebra
set_option maxHeartbeats 1200000
variable {k G : Type} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {C : Type 1} [Category.{0} C] [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
    (j : LinearBraidedEmbedding k (FDRep k G) C)

/-- Natale, Theorem 1.1 over the complex numbers. For every maximal
Tannakian subcategory the associated de-equivariantization is crossed
braided with the stated core, and equivariantization recovers C. -/
theorem core_classification (max : Maximal Tannakian (image j))
    (weak : IsWeaklyGroupTheoreticalFusion k C) :
    letI := j.ff.full
    letI := j.ff.faithful
    let et := functionAlgebra_connectedEtale j.F
    let A := algebra j.F
    let ρ := mapAction j.F (functionAlgebra k G) (rightTranslation k G)
    letI := et.1.1
    letI := fusion k A.X et
    letI := SimpleClass.fintype k (Modules j.F)
    letI : CentralMonObj A.X := braidedCentralMonObj A
    letI : IsCentralAction A ρ := ⟨fun g X => braiding_naturality_left (actHom A ρ g) X⟩
    letI := action j.F
    letI : RigidCategory (Modules j.F) := (fusion k A.X et).rigid
    letI : TensorGroupAction k G (Modules j.F) := GaloisAlgebra.tensorAction k A ρ
    letI : NeZero (Fintype.card G : k) := ⟨card_ne_zero_of_fullyFaithful j.F⟩
    ∃ (γ : FusionGrading k (Modules j.F) G) (b : CrossedBraiding γ),
      (∀ M, γ.component k (Modules j.F) 1 M ↔ IsLocalModule A.X M) ∧
      (letI := b.gauging
       Nonempty (LinearBraidedEquivalence k C (EquivariantObject G (Modules j.F)))) ∧
      letI := b.neutralBraidedFusion
      WeaklyAnisotropic k (γ.Component 1) ∧
      (letI := SimpleClass.fintype k (γ.Component 1)
       IsPointedTensorCategory (C := γ.Component 1) ∨ IsingSplittingOver k (γ.Component 1)) ∧
      (IsIntegralFusion (C := C) k → IsPointedTensorCategory (C := γ.Component 1)) := by
  let := j.ff.full
  let := j.ff.faithful
  let et := functionAlgebra_connectedEtale j.F
  let A := algebra j.F
  let ρ := mapAction j.F (functionAlgebra k G) (rightTranslation k G)
  let := et.1.1
  let := fusion k A.X et
  let := SimpleClass.fintype k (Modules j.F)
  let : CentralMonObj A.X := braidedCentralMonObj A
  let : IsCentralAction A ρ := ⟨fun g X => braiding_naturality_left (actHom A ρ g) X⟩
  let := action j.F
  let : RigidCategory (Modules j.F) := (fusion k A.X et).rigid
  let : TensorGroupAction k G (Modules j.F) := GaloisAlgebra.tensorAction k A ρ
  let : NeZero (Fintype.card G : k) := ⟨card_ne_zero_of_fullyFaithful j.F⟩
  obtain ⟨γ,b,h,e,w,u,int⟩ := core j max weak
  let := b.neutralBraided
  let := b.neutralBraidedFusion
  let := SimpleClass.fintype k (γ.Component 1)
  exact ⟨γ,b,h,e,w,w.classification u,int⟩

end CatLib.Deequivariantization
