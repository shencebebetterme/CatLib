/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Condensation.ModuleTensorator
public import CatLib.TensorCategory.Module.RightModuleTransport
/-
The braided functor on local modules induced by a braided functor.
-/
public import CatLib.TensorCategory.LocalModule.LaxLift
public import CatLib.TensorCategory.LocalModule.SplitTensor
public import Mathlib.CategoryTheory.Monoidal.CommMon_

@[expose] public section
/-!
# The functor on local modules induced by a braided functor

A braided functor `F : C ⥤ D` sends a commutative algebra `A` of `C` to a commutative algebra `F A`
of `D`, and a local module over `A` to a local module over `F A`. If `A` is separable, the resulting
functor is braided for the tensor products over `A` and over `F A`.

* `CatLib.LocalModules.map` is the functor from local modules over `A` to those over `F A`.
* `CatLib.LocalModules.mapBraided` is its braided structure.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory BraidedCategory Limits CatLib.TensorCategory
open scoped Obj

namespace CatLib.LocalModules
set_option backward.isDefEq.respectTransparency false
open CatLib.TensorCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]

section Functor

variable (F : C ⥤ D) [F.LaxBraided] (A : C) [MonObj A]

/-- Locality is preserved by lax braided functors. -/
theorem isLocalModule_map (M : LocalModules A) :
    IsLocalModule (F.obj A) ((RightModules.mapAlgebra F A).obj M.obj) := by
  change ((β_ (F.obj M.obj.A) (F.obj A)).hom ≫ (β_ (F.obj A) (F.obj M.obj.A)).hom) ≫
    Functor.LaxMonoidal.μ F M.obj.A A ≫ F.map M.obj.a = Functor.LaxMonoidal.μ F M.obj.A A ≫ F.map M.obj.a
  rw [Category.assoc, ← Functor.LaxBraided.braided_assoc, ← Functor.LaxBraided.braided_assoc,
    ← F.map_comp, ← F.map_comp, M.act_local]

/-- Restrict the right module functor over an algebra to its local modules. -/
def map : LocalModules A ⥤ LocalModules (F.obj A) :=
  (IsLocalModule (F.obj A)).lift ((IsLocalModule A).ι ⋙ RightModules.mapAlgebra F A)
    (isLocalModule_map F A)

end Functor

section Equivalence

open Functor
universe w

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  (F : C ⥤ D) [F.LaxBraided] (A : C) [MonObj A]

instance map_faithful [F.Faithful] : (map F A).Faithful where
  map_injective h := hom_ext (F.map_injective (congrArg (fun f => f.hom.f) h))

theorem map_full_of_moduleMap (ff : (RightModules.mapAlgebra F A).FullyFaithful) :
    (map F A).Full where
  map_surjective {M N} g := by
    exact ⟨(IsLocalModule A).homMk (ff.preimage g.hom),
      (IsLocalModule _).hom_ext (ff.map_preimage g.hom)⟩

/-- For a faithful lax braided functor, an epimorphic tensorator suffices
for detection of locality on a given action. -/
theorem isLocalModule_of_map [F.Faithful] (M : RightModules A)
    [Epi (LaxMonoidal.μ F M.A A)]
    (h : IsLocalModule (F.obj A) ((RightModules.mapAlgebra F A).obj M)) :
    IsLocalModule A M := by
  change ((β_ M.A A).hom ≫ (β_ A M.A).hom) ≫ M.a = M.a
  apply F.map_injective
  apply (cancel_epi (LaxMonoidal.μ F M.A A)).mp
  rw [Category.assoc, F.map_comp, F.map_comp, LaxBraided.braided_assoc, LaxBraided.braided_assoc,
    ← Category.assoc]
  exact h

theorem map_essSurj_of_moduleMap [F.Faithful] [∀ X, Epi (LaxMonoidal.μ F X A)]
    [(RightModules.mapAlgebra F A).IsEquivalence] : (map F A).EssSurj where
  mem_essImage N := by
    let G := RightModules.mapAlgebra F A
    let M := G.objPreimage N.obj
    let e : G.obj M ≅ N.obj := G.objObjPreimageIso N.obj
    let : Mono e.hom.f := (rightModuleMonad (F.obj A)).forget.map_mono e.hom
    have h : IsLocalModule A M :=
      isLocalModule_of_map F A M (isLocalModule_of_mono e.hom N.property)
    exact ⟨⟨M, h⟩, ⟨(IsLocalModule (F.obj A)).isoMk e⟩⟩

/-- An equivalence on all modules restricts to local modules if the
faithful lax braided functor has epimorphic tensorators against the algebra. -/
theorem map_isEquivalence_of_moduleMap [F.Faithful] [∀ X, Epi (LaxMonoidal.μ F X A)]
    [(RightModules.mapAlgebra F A).IsEquivalence] : (map F A).IsEquivalence where
  full := map_full_of_moduleMap F A (FullyFaithful.ofFullyFaithful _)
  essSurj := map_essSurj_of_moduleMap F A

section Linear

variable [Preadditive C] [MonoidalPreadditive C] [Preadditive D] [MonoidalPreadditive D]

instance map_additive [F.Additive] : (map F A).Additive where
  map_add := LocalModules.hom_ext F.map_add

instance map_linear (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C] [Linear k D]
    [MonoidalLinear k D] [F.Linear k] : (map F A).Linear k where
  map_smul f r := LocalModules.hom_ext (F.map_smul r f.hom.f)

end Linear

end Equivalence

section Strong
variable (F : C ⥤ D) [F.Braided] (A : C) [MonObj A]

instance map_full [F.Full] [F.Faithful] : (map F A).Full :=
  map_full_of_moduleMap F A
    (RightModules.mapAlgebraFullyFaithful F A (Functor.FullyFaithful.ofFullyFaithful F))

instance map_essSurj [F.Full] [F.Faithful] [F.EssSurj] : (map F A).EssSurj := by
  let : F.IsEquivalence := {}
  exact map_essSurj_of_moduleMap F A

instance map_isEquivalence [F.IsEquivalence] : (map F A).IsEquivalence where

end Strong

variable {A : C} [MonObj A]
variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
section Lax
variable (F : C ⥤ D) [F.LaxBraided] [IsCommMonObj A]

/-- The underlying object of the image of a local module is lax monoidal. -/
noncomputable instance mapForgetLaxMonoidal :
    (map F A ⋙ LocalModules.forget (F.obj A)).LaxMonoidal :=
  inferInstanceAs (LocalModules.forget A ⋙ F).LaxMonoidal

theorem compTensor_map (M N : LocalModules A) : compTensor (map F A) M N =
    Functor.LaxMonoidal.μ F M.obj.A N.obj.A ≫ F.map (tensorπ M N) := by
  change _ ≫ F.map (Functor.LaxMonoidal.μ (forget A) M N) = _
  rw [forget_tensorator]
  rfl

theorem compOne_map : compOne (map F A) = MonObj.one (X := F.obj A) := by
  change Functor.LaxMonoidal.ε F ≫ F.map (Functor.LaxMonoidal.ε (forget A)) = _
  rw [forget_ε]
  rfl

/-- The comparison on carriers is balanced for a lax braided functor. -/
theorem map_balanced (M N : LocalModules A) :
    ((map F A).obj M).obj.a ▷ ((map F A).obj N).obj.A ≫ compTensor (map F A) M N =
      (α_ _ _ _).hom ≫ ((map F A).obj M).obj.A ◁ ((β_ (F.obj A) ((map F A).obj N).obj.A).hom ≫
        ((map F A).obj N).obj.a) ≫ compTensor (map F A) M N := by
  rw [compTensor_map]
  exact RightModules.laxImage_balanced F (CommMon.mk A) M.obj N.obj

variable [HasCoequalizers D]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- It suffices to test invertibility of the comparison on pairs of local modules. -/
theorem isLaxLift_map_of_tensorator
    (e : ∀ M N : LocalModules A,
      IsIso (RightModules.laxImageTensorator F (CommMon.mk A) M.obj N.obj).f) :
    IsLaxLift (map F A) := by
  refine .mk (map_balanced F) (fun M N => ?_) (fun M N => ?_) ?_
  · rw [compTensor_map]
    change (Functor.LaxMonoidal.μ F M.obj.A N.obj.A ≫ F.map (LocalModules.tensorπ M N)) ▷ F.obj A ≫
        Functor.LaxMonoidal.μ F (M ⊗ N).obj.A A ≫ F.map (M ⊗ N).obj.a =
      (α_ (F.obj M.obj.A) (F.obj N.obj.A) (F.obj A)).hom ≫ F.obj M.obj.A ◁ (Functor.LaxMonoidal.μ F N.obj.A A ≫
        F.map N.obj.a) ≫ Functor.LaxMonoidal.μ F M.obj.A N.obj.A ≫ F.map (LocalModules.tensorπ M N)
    rw [comp_whiskerRight, Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc, ← F.map_comp,
      LocalModules.tensorπ_act, F.map_comp, Functor.LaxMonoidal.associativity_assoc,
      MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp]
  · have eq : tensorDesc (compTensor (map F A) M N) (map_balanced F M N) =
        (RightModules.laxImageTensorator F (CommMon.mk A) M.obj N.obj).f := by
      apply (cancel_epi (tensorπ ((map F A).obj M) ((map F A).obj N))).mp
      rw [tensorπ_desc, compTensor_map]
      exact (RightModules.quotient_laxImageTensorator F (CommMon.mk A) M.obj N.obj).symm
    rw [eq]
    exact e M N
  · rw [unitHom, compOne_map]
    change IsIso ((λ_ (F.obj A)).inv ≫ MonObj.one ▷ F.obj A ≫ MonObj.mul)
    rw [MonObj.one_mul, Iso.inv_hom_id]
    infer_instance

/-- The lift of a lax braided functor to local modules respects the braiding. -/
@[instance_reducible] noncomputable def mapBraidedOfLaxLift (lift : IsLaxLift (map F A)) :
    (map F A).Braided :=
  lift.braided fun M N => by
    rw [compTensor_map, compTensor_map]
    change (Functor.LaxMonoidal.μ F M.obj.A N.obj.A ≫ F.map (LocalModules.tensorπ M N)) ≫
        F.map (β_ M N).hom.hom.f = (β_ (F.obj M.obj.A) (F.obj N.obj.A)).hom ≫
        Functor.LaxMonoidal.μ F N.obj.A M.obj.A ≫ F.map (LocalModules.tensorπ N M)
    have h : LocalModules.tensorπ M N ≫ (β_ M N).hom.hom.f = (β_ M.obj.A N.obj.A).hom ≫ LocalModules.tensorπ N M :=
      LocalModules.tensorπ_braiding M N
    rw [Category.assoc, ← F.map_comp, h, F.map_comp, Functor.LaxBraided.braided_assoc]

end Lax

variable (F : C ⥤ D) [F.Braided] [IsCommMonObj A]

omit [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [IsCommMonObj A] in
/-- A morphism out of `F M ⊗ F N` that does not see on which factor `F A` acts coequalizes the images
of the two actions of `A` on `M ⊗ N`. -/
theorem map_act_δ (M N : LocalModules A) {Z : D} (p : F.obj M.obj.A ⊗ F.obj N.obj.A ⟶ Z)
    (h : (Functor.LaxMonoidal.μ F M.obj.A A ≫ F.map M.obj.a) ▷ F.obj N.obj.A ≫ p =
      (α_ (F.obj M.obj.A) (F.obj A) (F.obj N.obj.A)).hom ≫ F.obj M.obj.A ◁ ((β_ (F.obj A) (F.obj N.obj.A)).hom ≫
        Functor.LaxMonoidal.μ F N.obj.A A ≫ F.map N.obj.a) ≫ p) :
    F.map (M.obj.a ▷ N.obj.A) ≫ Functor.OplaxMonoidal.δ F M.obj.A N.obj.A ≫ p =
      F.map ((α_ M.obj.A A N.obj.A).hom ≫ M.obj.A ◁ ((β_ A N.obj.A).hom ≫ N.obj.a)) ≫
        Functor.OplaxMonoidal.δ F M.obj.A N.obj.A ≫ p := by
  rw [← cancel_epi (Functor.LaxMonoidal.μ F (M.obj.A ⊗ A) N.obj.A),
    ← cancel_epi (Functor.LaxMonoidal.μ F M.obj.A A ▷ F.obj N.obj.A)]
  rw [← Functor.LaxMonoidal.μ_natural_left_assoc, Functor.Monoidal.μ_δ_assoc,
    ← comp_whiskerRight_assoc, h, F.map_comp, Category.assoc,
    Functor.LaxMonoidal.associativity_assoc, ← Functor.LaxMonoidal.μ_natural_right_assoc,
    Functor.Monoidal.μ_δ_assoc, ← whiskerLeft_comp_assoc, F.map_comp,
    Functor.LaxBraided.braided_assoc]

variable [HasCoequalizers D]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- For a separable algebra `A` the functor preserves the tensor products over `A`. -/
theorem isLaxLift_map (hA : IsSeparableAlgebraObject A) : IsLaxLift (map F A) := by
  refine isLaxLift_map_of_tensorator F fun M N => ?_
  have : IsIdempotentComplete C := by
    rw [← Idempotents.isIdempotentComplete_iff_opposite,
      Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent]
    infer_instance
  have := hasSplitCoequalizer_tensor hA M N
  have hc : IsColimit (Cofork.ofπ (F.map (LocalModules.tensorπ M N)) _) :=
    isColimitOfHasCoequalizerOfPreservesColimit F (M.obj.a ▷ N.obj.A)
      ((α_ M.obj.A A N.obj.A).hom ≫ M.obj.A ◁ ((β_ A N.obj.A).hom ≫ N.obj.a))
  have : Epi (F.map (LocalModules.tensorπ M N)) := epi_of_isColimit_cofork hc
  obtain ⟨g, hg⟩ := Cofork.IsColimit.desc' hc _
    (map_act_δ F M N _ (LocalModules.tensorπ_condition ((map F A).obj M) ((map F A).obj N)))
  have : Epi (compTensor (map F A) M N) := by rw [compTensor_map]; infer_instance
  refine isIso_of_epi (tensorπ ((map F A).obj M) ((map F A).obj N)) (compTensor (map F A) M N)
    (g := g) ?_ ?_
  · rw [compTensor_map]
    exact RightModules.quotient_laxImageTensorator F (CommMon.mk A) M.obj N.obj
  · rw [compTensor_map, Category.assoc]
    exact (congrArg (_ ≫ ·) hg).trans (Functor.Monoidal.μ_δ_assoc F _ _ _)

/-- The *braided structure* on the functor `M ↦ F M` from local modules over a separable commutative
algebra `A` to local modules over `F A`: the isomorphism `F M ⊗_{F A} F N ≅ F (M ⊗_A N)` is induced by
the comparison `F M ⊗ F N ≅ F (M ⊗ N)`.

For fusion categories the requisite coequalizers and preservation hold automatically. -/
@[instance_reducible]
noncomputable def mapBraided (hA : IsSeparableAlgebraObject A) : (map F A).Braided :=
  mapBraidedOfLaxLift F (isLaxLift_map F hA)

end CatLib.LocalModules
