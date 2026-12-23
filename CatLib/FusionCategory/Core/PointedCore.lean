/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 11:54:36 +08:00
-/
module

public import CatLib.FusionCategory.PrimeDegrees.Burnside
public import CatLib.FusionCategory.Core.Recovery

/-! # Pointed cores for integral categories of dimension pᵃqᵇd -/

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

/-- Natale, Corollary 5.5. At every maximal Tannakian subcategory
the local modules are a pointed weakly anisotropic braided category. -/
theorem pointed_core {p q a b d : ℕ} (hp : p.Prime) (hq : q.Prime) (sq : Squarefree d)
    (nd : IsMugerNondegenerate C) (int : IsIntegralFusion (C := C) k)
    (size : fusionGlobalFPDim (C := C) k = (p^a*q^b*d : ℕ))
    (max : Maximal Tannakian (image j)) :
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
      IsPointedTensorCategory (C := γ.Component 1) := by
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
  obtain ⟨γ,b,comp,e,w,_,pt⟩ := core j max
    (PrimeDegrees.weak_of_two_prime_squarefree hp hq sq nd size)
  exact ⟨γ,b,comp,e,w,pt int⟩

end CatLib.Deequivariantization
