/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 01:36:03 +08:00
-/
module

public import CatLib.FusionCategory.Center.Rigid
public import CatLib.TensorCategory.Condensation.ExtensionEquivalence

/-! # The central lift of local modules

For the positive relative tensor product, a local module has a half-braiding
with every right module. Both hexagons descend along the tensor quotient.
The cancellation proofs adapt Mathlib's descent of braidings along faithful
functors. See DMNO, §3.5 and Corollary 3.30, with the tensor convention reversed.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory Limits
set_option backward.isDefEq.respectTransparency false


namespace LocalModules
open RightModules
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  (A : C) [MonObj A] [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

local instance (M N : RightModules A) : Epi (Functor.LaxMonoidal.μ (rightModuleMonad A).forget M N) := by
  rw [RightModules.forget_tensorator]; infer_instance
local instance (M N P : RightModules A) : Epi (Functor.LaxMonoidal.μ (rightModuleMonad A).forget M N ▷ (rightModuleMonad A).forget.obj P) := by
  rw [RightModules.forget_tensorator]; infer_instance
local instance (M N P : RightModules A) : Epi ((rightModuleMonad A).forget.obj M ◁ Functor.LaxMonoidal.μ (rightModuleMonad A).forget N P) := by
  rw [RightModules.forget_tensorator]; infer_instance

@[reassoc] theorem localCrossing_tensorator (M : LocalModules A) (T : RightModules A) :
    Functor.LaxMonoidal.μ (rightModuleMonad A).forget M.obj T ≫ (rightModuleMonad A).forget.map (localCrossing M.obj T M.property) =
      (β_ M.obj.A T.A).hom ≫ Functor.LaxMonoidal.μ (rightModuleMonad A).forget T M.obj := by
  simp only [RightModules.forget_tensorator]
  exact tensorQuotient_localCrossing M.obj T M.property

/-- The mixed crossing with the regular module is the unit half-braiding. -/
theorem localCrossing_unit (M : LocalModules A) :
    localCrossing M.obj (𝟙_ (RightModules A)) M.property = (ρ_ M.obj).hom ≫ (λ_ M.obj).inv := by
  apply (cancel_mono (λ_ M.obj).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply Monad.Algebra.Hom.ext
  apply (cancel_epi (tensorQuotient M.obj (𝟙_ (RightModules A)))).mp
  change _ ≫ (localCrossing _ _ _).f ≫ (λ_ M.obj).hom.f = _
  rw [tensorQuotient_localCrossing_assoc, quotient_leftUnitor, quotient_rightUnitor]
  change (β_ M.obj.A A).hom ≫ (β_ A M.obj.A).hom ≫ M.obj.a = M.obj.a
  simpa only [Category.assoc] using (show ((β_ M.obj.A A).hom ≫ (β_ A M.obj.A).hom) ≫ M.obj.a = M.obj.a from M.property)

variable [LeftRigidCategory (RightModules A)]

/-- The ambient crossing with a local module gives a half-braiding on all of
`C_A`. Invertibility follows from left rigidity of the module category. -/
def halfBraiding (M : LocalModules A) : HalfBraiding M.obj := by
  let c := fun T => localCrossing M.obj T M.property
  apply FusionCenter.halfBraidingOfLax c
  · exact descendedCrossing_natural (rightModuleMonad A).forget M.obj c (localCrossing_tensorator A M)
  · exact localCrossing_unit A M
  · intro T S
    have h := descendedCrossing_hexagon (rightModuleMonad A).forget M.obj c (localCrossing_tensorator A M) T S
    rw [Iso.eq_inv_comp]
    apply (cancel_mono (α_ T S M.obj).hom).mp
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h

/-- Lift local modules to `Z(C_A)`, preserving the original module on carriers. -/
def centerEmbedding : LocalModules A ⥤ Center (RightModules A) where
  obj M := ⟨M.obj, halfBraiding A M⟩
  map {M N} f := ⟨f.hom, fun T => by
    apply (rightModuleMonad A).forget.map_injective
    apply (cancel_epi (Functor.LaxMonoidal.μ (rightModuleMonad A).forget M.obj T)).mp
    change _ ≫ (rightModuleMonad A).forget.map (f.hom ▷ T ≫ localCrossing N.obj T N.property) =
      _ ≫ (rightModuleMonad A).forget.map (localCrossing M.obj T M.property ≫ T ◁ f.hom)
    rw [Functor.map_comp, ← Functor.LaxMonoidal.μ_natural_left_assoc, Functor.map_comp,
      localCrossing_tensorator A N T, localCrossing_tensorator_assoc A M T]
    erw [braiding_naturality_left_assoc,
      Functor.LaxMonoidal.μ_natural_right]
    rfl⟩

/-- All module maps between local modules respect their half-braidings. -/
def centerEmbeddingFullyFaithful : (centerEmbedding A).FullyFaithful where
  preimage f := (IsLocalModule A).homMk f.f
  map_preimage _ := Center.ext _ _ rfl
  preimage_map _ := rfl

omit [LeftRigidCategory (RightModules A)] in
/-- Moving the regular module past `T` gives `ρ_T⁻¹ ∘ λ_T`. -/
theorem unit_localCrossing (T : RightModules A) :
    localCrossing (𝟙_ (RightModules A)) T (𝟙_ (LocalModules A)).property =
      (λ_ T).hom ≫ (ρ_ T).inv := by
  apply (cancel_mono (ρ_ T).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply Monad.Algebra.Hom.ext
  apply (cancel_epi (tensorQuotient (𝟙_ (RightModules A)) T)).mp
  change _ ≫ (localCrossing _ _ (𝟙_ (LocalModules A)).property).f ≫ (ρ_ T).hom.f = _
  erw [tensorQuotient_localCrossing_assoc, quotient_rightUnitor, quotient_leftUnitor]
  rfl

/-- The tensor unit of the center maps to the regular local module by the identity on `A`. -/
def centerEmbeddingUnitIso : 𝟙_ (Center (RightModules A)) ≅ (centerEmbedding A).obj (𝟙_ _) := by
  let f : 𝟙_ (Center (RightModules A)) ⟶ (centerEmbedding A).obj (𝟙_ _) :=
    ⟨𝟙 _, fun T => by
      change 𝟙 _ ▷ T ≫ localCrossing _ T (𝟙_ (LocalModules A)).property =
        ((λ_ T).hom ≫ (ρ_ T).inv) ≫ T ◁ 𝟙 _
      erw [unit_localCrossing A T]
      simp⟩
  let : IsIso f.f := by change IsIso (𝟙 _); infer_instance
  exact Center.isoMk f

/-- The identity of `M ⊗_A N` intertwines its descended crossing with the
tensor of the two half-braidings in the center. -/
def centerEmbeddingTensorIso (M N : LocalModules A) :
    (centerEmbedding A).obj M ⊗ (centerEmbedding A).obj N ≅ (centerEmbedding A).obj (M ⊗ N) := by
  let f : (centerEmbedding A).obj M ⊗ (centerEmbedding A).obj N ⟶ (centerEmbedding A).obj (M ⊗ N) :=
    ⟨𝟙 _, fun T => by
      have h := descendedCrossing_tensor (rightModuleMonad A).forget M.obj N.obj T _ _ _
        (localCrossing_tensorator A M T) (localCrossing_tensorator A N T)
        (localCrossing_tensorator A (M ⊗ N) T)
      rw [Iso.inv_comp_eq] at h
      change 𝟙 _ ▷ T ≫ localCrossing _ T (M ⊗ N).property =
        ((α_ _ _ _).hom ≫ M.obj ◁ localCrossing _ T N.property ≫ (α_ _ _ _).inv ≫
          localCrossing _ T M.property ▷ N.obj ≫ (α_ _ _ _).hom) ≫ T ◁ 𝟙 _
      simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
        congrArg (· ≫ (α_ T M.obj N.obj).hom) h⟩
  let : IsIso f.f := by change IsIso (𝟙 _); infer_instance
  exact Center.isoMk f

instance centerEmbeddingMonoidal : (centerEmbedding A).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := centerEmbeddingUnitIso A
    μIso := centerEmbeddingTensorIso A
    μIso_hom_natural_left := fun f N => by
      apply Center.ext
      change f.hom ▷ N.obj ≫ 𝟙 _ = 𝟙 _ ≫ f.hom ▷ N.obj
      simp
    μIso_hom_natural_right := fun M f => by
      apply Center.ext
      change M.obj ◁ f.hom ≫ 𝟙 _ = 𝟙 _ ≫ M.obj ◁ f.hom
      simp
    associativity := fun M N P => by
      apply Center.ext
      change 𝟙 _ ▷ P.obj ≫ 𝟙 _ ≫ (α_ M.obj N.obj P.obj).hom =
        (α_ M.obj N.obj P.obj).hom ≫ M.obj ◁ 𝟙 _ ≫ 𝟙 _
      simp
    left_unitality := fun M => by
      apply Center.ext
      change (λ_ M.obj).hom = 𝟙 _ ▷ M.obj ≫ 𝟙 _ ≫ (λ_ M.obj).hom
      simp
    right_unitality := fun M => by
      apply Center.ext
      change (ρ_ M.obj).hom = M.obj ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ M.obj).hom
      simp }

/-- The central embedding preserves the local braiding `c̄_{M,N}`. -/
instance centerEmbeddingBraided : (centerEmbedding A).Braided where
  braided M N := by
    apply Center.ext
    change 𝟙 _ ≫ localCrossing M.obj N.obj M.property = localCrossing M.obj N.obj M.property ≫ 𝟙 _
    simp

end LocalModules
end CatLib
