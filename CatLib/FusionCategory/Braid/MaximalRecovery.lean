/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:49:45 +08:00
-/
module

public import CatLib.FusionCategory.Braid.MaximalGauging

/-! # Property F by de-equivariantizing a maximal Tannakian subcategory -/

@[expose] public section
noncomputable section
namespace CatLib.Deequivariantization
open CategoryTheory MonoidalCategory Limits BraidedCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency false
universe u
open RightModules FiniteGroupRepresentations GaloisAlgebra
set_option maxHeartbeats 1200000
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
    (F : FDRep k G ⥤ C) [F.Braided] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]

local notation "A" => algebra F
local notation "D" => Modules F
local notation "ρ" => mapAction F (functionAlgebra k G) (rightTranslation k G)

include F in
theorem propertyF (int : IsIntegralFusion (C := C) k)
    (weak : IsWeaklyGroupTheoreticalFusion k C) (nd : IsMugerNondegenerate C)
    (bound : ClosedSimpleClasses.TannakianBound k C (Fintype.card G)) : ArtinBraid.PropertyF C := by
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
  obtain ⟨γ,b,_,_,⟨br⟩⟩ := exists_crossed_recovery F
  let := b.gauging
  let := b.gaugedFusion
  let e := recovery F
  let : e.functor.Braided := br
  let : e.functor.Additive := ⟨by
    intro X Y f g
    exact EquivariantObject.Hom.ext (Monad.Algebra.Hom.ext (by
      change (f + g) ▷ (A).X = f ▷ (A).X + g ▷ (A).X
      simp))⟩
  let : e.functor.Linear k := ⟨by
    intro X Y f r
    exact EquivariantObject.Hom.ext (Monad.Algebra.Hom.ext (by
      change (r • f) ▷ (A).X = r • (f ▷ (A).X)
      simp))⟩
  let E : LinearBraidedEquivalence k C (EquivariantObject G (D)) :=
    { equiv := e, braided := br }
  exact b.maximal_gauging int weak nd bound E

end CatLib.Deequivariantization
