/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:41:25 +08:00
-/
module

public import CatLib.FusionCategory.Core.Maximal
public import CatLib.FusionCategory.Grading.PrimeDeequivariantization
public import CatLib.TensorCategory.Crossed.TannakianRecovery

/-! # The neutral component at an arbitrary maximal Tannakian subcategory -/

@[expose] public section
noncomputable section
namespace CatLib.Deequivariantization
open CategoryTheory MonoidalCategory Limits BraidedCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts FusionGrading.neutralFusionCategory
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
open FusionSeries ClosedSimpleClasses
universe u
open RightModules FiniteGroupRepresentations GaloisAlgebra
set_option maxHeartbeats 1200000
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
    (j : LinearBraidedEmbedding k (FDRep k G) C)

/-- The neutral component consists of the local modules. It is weakly
anisotropic and weakly group-theoretical, and pointed in the integral case. -/
theorem core (max : Maximal Tannakian (image j))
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
      IsWeaklyGroupTheoreticalFusion k (γ.Component 1) ∧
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
  obtain ⟨γ,b,comp,_,⟨br⟩⟩ := exists_crossed_recovery j.F
  let := b.gauging
  let := b.gaugedFusion
  let e := recovery j.F
  let : e.functor.Braided := br
  let : e.functor.Additive := ⟨by
    intro X Y f g
    exact EquivariantObject.Hom.ext (Monad.Algebra.Hom.ext (by
      change (f + g) ▷ A.X = f ▷ A.X + g ▷ A.X
      simp))⟩
  let : e.functor.Linear k := ⟨by
    intro X Y f r
    exact EquivariantObject.Hom.ext (Monad.Algebra.Hom.ext (by
      change (r • f) ▷ A.X = r • (f ▷ A.X)
      simp))⟩
  let E : LinearBraidedEquivalence k C (EquivariantObject G (Modules j.F)) :=
    { equiv := e, braided := br }
  let := b.neutralBraided
  let := b.neutralBraidedFusion
  let := SimpleClass.fintype k (γ.Component 1)
  have w := b.neutral_weaklyAnisotropic j E max (fun V => free_isSumOfTensorUnits j.F V)
  have u := b.neutral_weak E weak
  exact ⟨γ,b,fun M => (comp 1 M).trans (isTwistedLocal_one A ρ M),
    ⟨E⟩,w,u,fun int => w.pointed u (b.neutral_integral E int)⟩

end CatLib.Deequivariantization
