/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:48:46 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.ReverseClasses

/-! # Matching the two regular endpoints of a factorization -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
open scoped MonoidalRightAction
open Functor.LeftLinear Functor.LaxLeftLinear
open RelativeSequence.ExteriorRight
attribute [local instance] reverseAbelian
set_option backward.isDefEq.respectTransparency false
open RelativeSequence
variable {k : Type v} [Field k] {C D : Type*}
    [Category.{v} C] [Category.{v} D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    (d : DualModel k D D C)

set_option quotPrecheck false
local notation "V" => ModuleFunctor.regularDualEquivalence k C
local notation "J" => firstFactor d

theorem firstFactor_equivalence : (J).IsEquivalence :=
  ((unmopEquiv C).trans d.base).isEquivalence_functor

/-- Choose the model of the regular dual inverse to the given
identification of the reversed quotient. -/
def partner : DualModel k C C D := by
  let := firstFactor_equivalence d
  let H := (J).asEquivalence
  let : H.functor.Monoidal := (inferInstance : (J).Monoidal)
  let : H.inverse.Monoidal := H.inverseMonoidal
  let F := H.inverse ⋙ (V).functor
  let : F.Additive := F.additive_of_preserves_binary_products
  refine ⟨H.symm.trans (V),(inferInstance : F.Monoidal),(inferInstance : F.Additive),?_⟩
  let := d.base_linear
  let : H.functor.Linear k := inferInstanceAs ((unmopFunctor C ⋙ d.base.functor).Linear k)
  let : H.inverse.Linear k := CategoryTheory.Equivalence.inverseLinear k H
  let : (V).functor.Linear k := by
    constructor
    intro X Y g r
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    change m ◁ (r • g.unmop) = r • (m ◁ g.unmop)
    simp
  exact (inferInstance : F.Linear k)

theorem partner_cancel :
    letI := (partner d).monoidal
    letI : (V).inverse.Monoidal := (V).inverseMonoidal
    ∃ e : (J) ⋙ (partner d).equiv.functor ⋙ (V).inverse ≅ 𝟭 Cᴹᵒᵖ, e.hom.IsMonoidal := by
  let := firstFactor_equivalence d
  let H := (J).asEquivalence
  let : H.functor.Monoidal := (inferInstance : (J).Monoidal)
  let : H.inverse.Monoidal := H.inverseMonoidal
  let : (V).inverse.Monoidal := (V).inverseMonoidal
  let : (V).unitIso.inv.IsMonoidal := inferInstanceAs (V).unitIso.inv.IsMonoidal
  let : H.unitIso.inv.IsMonoidal := inferInstanceAs H.unitIso.inv.IsMonoidal
  let u := Functor.associator H.inverse (V).functor (V).inverse ≪≫
    Functor.isoWhiskerLeft H.inverse (V).unitIso.symm ≪≫ Functor.rightUnitor H.inverse
  let e := Functor.isoWhiskerLeft H.functor u ≪≫ H.unitIso.symm
  have h : e.hom.IsMonoidal := by
    simp only [e,u,Iso.trans_hom,Iso.symm_hom,Functor.isoWhiskerLeft_hom]
    infer_instance
  exact ⟨e,h⟩

end CatLib.FiniteFactorization
