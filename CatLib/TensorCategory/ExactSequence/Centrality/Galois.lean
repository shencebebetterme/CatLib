/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 13:10:33 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.Characters
public import CatLib.TensorCategory.Deequivariantization.Galois

/-! # The Galois map of the induced algebra -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace KernelOrbit
open TensorFunctor Functor.LaxMonoidal Functor.Monoidal Functor.OplaxMonoidal
variable {k : Type*} [Field k] {C D : Type*} {G : Type} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [TensorCategory k D] {F : C ⥤ D}
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F] [Group G] (r : KernelOrbit k F G)
    {R : D ⥤ C} (b : F ⊣ R) (n : IsNormalTensorFunctor F)
local notation "A" => Mon.X (inducedUnitAlgebra b)
local notation "e" => b.counit.app (𝟙_ D)

open GaloisAlgebra
local notation "z" => onUnit k b n
local notation "B" => inducedUnitAlgebra b
local notation "t" => r.action b n

variable [Finite G]

def evaluations : F.obj (A) ⟶ ⨁ fun _ : G => 𝟙_ D :=
  biproduct.lift fun g => F.map (r.translate b n g⁻¹) ≫ e

@[reassoc] theorem column (f : r.P ⟶ A) (g : G) :
    r.point ≫ F.map f ≫ r.evaluations b n ≫ biproduct.π _ g =
      r.basis g⁻¹ ≫ F.map f ≫ e := by
  unfold evaluations
  erw [biproduct.lift_π,← assoc r.point,translate_eval,r.natural _ r.trivial z,assoc,r.orbit]

instance evaluations_iso : IsIso (r.evaluations b n) := by
  classical
  let := Fintype.ofFinite G
  let V := fun _ : G => 𝟙_ D
  apply IsSumOfTensorUnits.isIso_of_vectors z (IsSumOfTensorUnits.sum
    (V := V) fun _ => IsSumOfTensorUnits.unit)
  let d := IsSumOfTensorUnits.dualEquiv k r.trivial
  constructor
  · intro x y h
    obtain ⟨f,rfl⟩ := (r.represents _ z).surjective x
    obtain ⟨l,rfl⟩ := (r.represents _ z).surjective y
    suffices f = l by rw [this]
    apply (b.homEquiv _ _).symm.injective
    apply d.injective
    apply r.basis.ext
    intro g
    have w := congrArg (fun p => p ≫ biproduct.π V g⁻¹) h
    simp only [assoc] at w
    erw [column,column,inv_inv] at w
    exact congrArg (IsSumOfTensorUnits.scalar k) w
  · intro x
    let u := fun g : G => IsSumOfTensorUnits.scalar k (x ≫ biproduct.π V g⁻¹)
    let v := r.basis.constr k u
    let f := b.homEquiv _ _ (d.symm v)
    refine ⟨r.point ≫ F.map f,?_⟩
    apply biproduct.hom_ext
    intro g
    change ((r.point ≫ F.map f) ≫ _) ≫ _ = _
    erw [assoc,assoc,column]
    apply (IsSumOfTensorUnits.scalar k).injective
    change d ((b.homEquiv _ _).symm f) (r.basis g⁻¹) = _
    rw [show f = b.homEquiv _ _ (d.symm v) from rfl,Equiv.symm_apply_apply,
      LinearEquiv.apply_symm_apply]
    simp [v,u,V]

theorem canonical_eq [R.Additive] :
    canonicalMap (B) (t) = (rightFormula b (𝟙_ D) (A)).hom ≫
      R.map (λ_ (F.obj (A))).hom ≫ R.map (r.evaluations b n) ≫
      (R.mapBiproduct (fun _ : G => 𝟙_ D)).hom := by
  apply biproduct.hom_ext
  intro g
  rw [canonicalMap_π,assoc,assoc,assoc,Functor.mapBiproduct_hom]
  erw [biproduct.lift_π,← R.map_comp,evaluations,biproduct.lift_π]
  apply (b.homEquiv _ _).symm.injective
  change F.map (A ◁ r.translate b n g⁻¹ ≫ MonObj.mul) ≫ e =
    F.map (_ ≫ R.map _ ≫ R.map _) ≫ e
  simp only [F.map_comp,assoc]
  erw [mul_counit,← δ_natural_right_assoc,
    b.counit.naturality,b.counit.naturality_assoc,rightFormula_counit_assoc]
  simp only [Functor.id_map]
  erw [tensorHom_def',assoc,← whiskerLeft_comp_assoc,whisker_exchange_assoc,
    ← unitors_equal,leftUnitor_naturality]
  rfl

instance galois : IsIso (canonicalMap (B) (t)) := by
  let := b.isRightAdjoint
  let := R.additive_of_preserves_binary_products
  rw [canonical_eq]
  infer_instance

end KernelOrbit
end CatLib
