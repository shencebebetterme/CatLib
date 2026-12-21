/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 11:49:35 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Reconstruction
public import CatLib.TensorCategory.ExactSequence.FiniteKernel

/-! # Exactness of a faithful right adjoint to a normal tensor functor

For Bruguières–Natale, Corollary 5.8. Normality makes the image of
a morphism into the induced algebra trivial after applying F. Rigidity
then reduces exactness to epimorphisms onto the tensor unit.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
open Functor.OplaxMonoidal
open scoped CentralMonObj
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe v
namespace TensorFunctor
variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [TensorCategory k C] [TensorCategory k D] {F : C ⥤ D}
    [F.Monoidal] {R : D ⥤ C} (a : F ⊣ R)

include k a in
theorem epi_map_image {X Y : C} (p : X ⟶ Y) [Epi p] : Epi (R.map (F.map p)) := by
  have eq : p ▷ R.obj (𝟙_ D) ≫ (project a Y).hom = (project a X).hom ≫ R.map (F.map p) := by
    apply (a.homEquiv _ _).symm.injective
    rw [Adjunction.homEquiv_naturality_right_symm,Adjunction.homEquiv_counit,
      Adjunction.homEquiv_counit, F.map_comp,assoc,project_counit,project_counit,
      ← δ_natural_left_assoc,← whisker_exchange_assoc,assoc,assoc]
    erw [rightUnitor_naturality]
  have : Epi (p ▷ R.obj (𝟙_ D)) := inferInstanceAs (Epi ((tensorRight _).map p))
  exact epi_of_epi_fac eq.symm

include a in
theorem epi_map_whisker {X Y : D} (q : X ⟶ Y) [Epi (R.map q)] (V : C) :
    Epi (R.map (q ▷ F.obj V)) := by
  have eq : R.map q ▷ V ≫ (rightFormula a Y V).hom =
      (rightFormula a X V).hom ≫ R.map (q ▷ F.obj V) := by
    apply (a.homEquiv _ _).symm.injective
    rw [Adjunction.homEquiv_naturality_right_symm,Adjunction.homEquiv_counit,
      Adjunction.homEquiv_counit, F.map_comp,assoc,rightFormula_counit,rightFormula_counit,
      ← δ_natural_left_assoc,← comp_whiskerRight,assoc,← comp_whiskerRight]
    erw [a.counit.naturality]
    rfl
  have : Epi (R.map q ▷ V) := inferInstanceAs (Epi ((tensorRight V).map (R.map q)))
  exact epi_of_epi_fac eq.symm

variable [F.Additive] [IsTensorFunctor k F] [R.Faithful]

include a in
theorem epi_map_to_unit (h : IsNormalTensorFunctor F) {X : D} (q : X ⟶ 𝟙_ D) [Epi q] :
    Epi (R.map q) := by
  let : Simple (𝟙_ D) := RingCategory.simpleUnit k
  let := limits k (F := F)
  let := a.isRightAdjoint
  let := R.additive_of_preserves_binary_products
  let i := image.ι (R.map q)
  let p := factorThruImage (R.map q)
  have t := (IsNormalTensorFunctor.iff_right k (leftFromRight a).2 a).mp h
  have s := IsSumOfTensorUnits.subobject k t (F.map i)
  have w : F.map p ≫ F.map i ≫ a.counit.app (𝟙_ D) = a.counit.app X ≫ q := by
    rw [← assoc,← F.map_comp,show p ≫ i = R.map q from image.fac _]
    exact a.counit.naturality q
  have nz : F.map i ≫ a.counit.app (𝟙_ D) ≠ 0 := by
    intro hz
    rw [hz,comp_zero] at w
    exact Simple.not_isZero (𝟙_ D) (IsZero.of_epi_eq_zero (a.counit.app X ≫ q) w.symm)
  let := epi_of_nonzero_to_simple (Y := 𝟙_ D) nz
  let := s.split (LocallyFinite.finite_length (k := k) _) (F.map i ≫ a.counit.app (𝟙_ D))
  let := epi_map_image k a p
  have e : Epi (R.map (a.counit.app X) ≫ R.map q) := by
    rw [← R.map_comp,← w,R.map_comp]
    infer_instance
  exact epi_of_epi (R.map (a.counit.app X)) _

include a in
/-- Pull back the transpose of the counit, so the new epimorphism
has target the tensor unit. -/
theorem preserves_epis_of_normal (h : IsNormalTensorFunctor F) : R.PreservesEpimorphisms := by
  constructor
  intro X Y f hf
  let V := F.obj (R.obj Y)
  let b := tensorRightAdjunction V (Vᘁ)
  let g := b.homEquiv (𝟙_ D) Y ((λ_ V).hom ≫ a.counit.app Y)
  let j := (tensorRight (Vᘁ)).map f
  let q := pullback.fst g j
  let u := pullback.snd g j
  have : Epi j := by unfold j; infer_instance
  have : Epi q := by unfold q; infer_instance
  let := epi_map_to_unit k a h q
  have : Epi (R.map (q ▷ V)) := epi_map_whisker k a q (R.obj Y)
  let z := (b.homEquiv _ X).symm u
  have eq : z ≫ f = q ▷ V ≫ (λ_ V).hom ≫ a.counit.app Y := by
    apply (b.homEquiv _ _).injective
    unfold z
    rw [b.homEquiv_naturality_right,show q ▷ V = (tensorRight V).map q from rfl,
      b.homEquiv_naturality_left,Equiv.apply_symm_apply]
    exact pullback.condition.symm
  have : Epi (R.map (a.counit.app Y)) := epi_of_epi_fac (a.right_triangle_components Y)
  apply epi_of_epi_fac (show R.map z ≫ R.map f = R.map (q ▷ V) ≫ R.map (λ_ V).hom ≫
    R.map (a.counit.app Y) by rw [← R.map_comp,eq,R.map_comp,R.map_comp])

include a in
theorem exact_of_normal (h : IsNormalTensorFunctor F) : PreservesFiniteColimits R := by
  let := a.isRightAdjoint
  let := R.additive_of_preserves_binary_products
  let := preserves_epis_of_normal k a h
  let := Functor.preservesHomology_of_preservesEpis_and_kernels R
  exact Functor.preservesFiniteColimits_of_preservesHomology R

end TensorFunctor

namespace TensorExactSequence
open TensorFunctor
variable (k : Type*) [Field k] {C D : Type*} [Category.{v} C] [Category.{v} D]
    [TensorCategory k C] [TensorCategory k D] {F : C ⥤ D}
    [F.Monoidal] [F.Additive] [IsTensorFunctor k F] {R : D ⥤ C} (a : F ⊣ R)
    {B : Type*} [Category* B] {i : B ⥤ C} (s : TensorExactSequence i F)
local notation "A" => Mon.X (inducedUnitAlgebra a)
local notation "K" => modules a
local notation "J" => Monad.free (rightModuleMonad (A))

include s in
/-- Corollary 5.8. Dominance supplies faithfulness, normality gives
exactness. The comparison preserves the original kernel embedding. -/
theorem central_presentation :
    TensorExactSequence i (J) ∧
    (∀ P : ObjectProperty C, IsTensorSubcategory P → (i.essImage ≤ P ↔ P (A))) ∧
    (K).IsEquivalence ∧ (K).Linear k ∧
    ∃ _m : (K).Monoidal, (triangle a).hom.IsMonoidal := by
  let := (DominantBySubobjects.iff_right k a).mp s.dominant
  let := exact_of_normal k a s.normal
  refine ⟨free_sequence k a s,?_,modules_equivalence a,modulesLinear k a,strong a,triangle_monoidal a⟩
  intro P p
  rw [show i.essImage = tensorKernel F from funext fun X => propext (s.kernel X)]
  exact kernel_generated k a s.normal P p

end TensorExactSequence
end CatLib
