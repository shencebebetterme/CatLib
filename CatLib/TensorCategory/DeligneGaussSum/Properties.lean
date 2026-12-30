/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.DeligneGaussSum.
-/
module
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.TensorCategory.DeligneGaussSum
public import CatLib.TensorCategory.ProdTwist
public import CatLib.TensorCategory.FusionSubcategory.Properties
public import CatLib.TensorCategory.RibbonDual.Properties
public import CatLib.TensorCategory.RibbonScalarDim
public import CatLib.TensorCategory.GaussSum.Properties

@[expose] public section
open CatLib
/-! # Gauss sums of a Deligne product -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple
open scoped TensorProduct

universe w v u₁ u₂ u₃

namespace CatLib.TensorCategory

section Trace

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D]
  {E : Type u₃} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [RightRigidCategory E]

/-- Let `T : C × D ⥤ E` be a monoidal functor that is braided for the direct product braiding
and carries the pair of automorphisms `θ`, `θ'` of the identity functors to `θE`.  Then the
trace of `T (f, g)` with respect to `θE` is the image under `T` of the pair of the traces of
`f` and `g`, transported along the unit isomorphism of `T`. -/
theorem ribbonTrace_map_prod (T : C × D ⥤ E) [T.Monoidal] (hT : IsProdBraided T)
    (θ : 𝟭 C ≅ 𝟭 C) (θ' : 𝟭 D ≅ 𝟭 D) (θE : 𝟭 E ≅ 𝟭 E)
    (hθ : IsProdTwist T θ θ' θE)
    {X : C} {Y : D} (f : X ⟶ X) (g : Y ⟶ Y) :
    ribbonTrace θE (T.map (Prod.mkHom f g)) =
      ε T ≫ T.map (Prod.mkHom (ribbonTrace θ f) (ribbonTrace θ' g)) ≫ η T := by
  let _ : ExactPairing (C := C × D) (X, Y) ((Xᘁ : C), (Yᘁ : D)) :=
    prodExactPairing X (Xᘁ : C) Y (Yᘁ : D)
  let _ : ExactPairing (T.obj (X, Y)) (T.obj ((Xᘁ : C), (Yᘁ : D))) :=
    CatLib.mapExactPairing T (X, Y) ((Xᘁ : C), (Yᘁ : D))
  rw [ribbonTrace_eq_of_exactPairing θE (T.obj (X, Y)) (T.obj ((Xᘁ : C), (Yᘁ : D)))
      (T.map (Prod.mkHom f g)),
    ribbonTrace_eq_of_exactPairing θ X (Xᘁ : C) f,
    ribbonTrace_eq_of_exactPairing θ' Y (Yᘁ : D) g]
  change (ε T ≫ T.map (Prod.mkHom (η_ X (Xᘁ : C)) (η_ Y (Yᘁ : D))) ≫
        δ T (X, Y) ((Xᘁ : C), (Yᘁ : D))) ≫
      (T.map (Prod.mkHom f g) ≫ θE.hom.app (T.obj (X, Y))) ▷ T.obj ((Xᘁ : C), (Yᘁ : D)) ≫
      (β_ (T.obj (X, Y)) (T.obj ((Xᘁ : C), (Yᘁ : D)))).hom ≫
      (μ T ((Xᘁ : C), (Yᘁ : D)) (X, Y) ≫
        T.map (Prod.mkHom (ε_ X (Xᘁ : C)) (ε_ Y (Yᘁ : D))) ≫ η T) = _
  have hb := hT X (Xᘁ : C) Y (Yᘁ : D)
  rw [hθ X Y, ← T.map_comp]
  simp only [Category.assoc]
  rw [δ_natural_left_assoc, ← reassoc_of% hb]
  dsimp only [Functor.id_obj]
  rw [Functor.Monoidal.δ_μ_assoc]
  simp only [← T.map_comp_assoc]
  rfl

end Trace

section Scalar

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] [RightRigidCategory E]
  {T : C × D ⥤ E} {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θE : 𝟭 E ≅ 𝟭 E}

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] [MonoidalCategory E] [BraidedCategory E]
  [RightRigidCategory E] in
/-- The twist of `T (X, Y)` is the product of the twists of `X` and `Y`, for objects `X` and
`Y` whose endomorphism rings are the ground field. -/
theorem twistScalar_map_prod (hT : IsDeligneProduct k T)
    (hθ : IsProdTwist T θ θ' θE)
    {X : C} {Y : D} (hX : Function.Bijective (algebraMap k (End X)))
    (hY : Function.Bijective (algebraMap k (End Y))) :
    twistScalar k θE (T.obj (X, Y)) = twistScalar k θ X * twistScalar k θ' Y := by
  have h1 : θE.hom.app (T.obj (X, Y)) =
      (twistScalar k θ X * twistScalar k θ' Y) • 𝟙 (T.obj (X, Y)) := by
    rw [hθ, ← hT.isBilinear.map_smul_id_smul_id, twistScalar_smul_id k θ hX, twistScalar_smul_id k θ' hY]
  change endScalar k (θE.hom.app (T.obj (X, Y))) = _
  rw [h1]
  exact endScalar_smul_id k (hT.id_ne_zero (id_ne_zero_of_bijective_algebraMap hX)
    (id_ne_zero_of_bijective_algebraMap hY)) _

/-- The dimension of `T (X, Y)` is the product of the dimensions of `X` and `Y`, when the
endomorphism rings of the unit objects of `C` and `D` are the ground field. -/
theorem ribbonScalarDim_map_prod [T.Monoidal] (hT : IsDeligneProduct k T)
    (hb : IsProdBraided T)
    (hθ : IsProdTwist T θ θ' θE)
    (hC : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hD : Function.Bijective (algebraMap k (End (𝟙_ D)))) (X : C) (Y : D) :
    ribbonScalarDim k θE (T.obj (X, Y)) = ribbonScalarDim k θ X * ribbonScalarDim k θ' Y := by
  have hne : 𝟙 (𝟙_ E) ≠ 0 := by
    intro h0
    have h1 : 𝟙 (T.obj (𝟙_ (C × D))) = 0 := by
      rw [← Functor.Monoidal.η_ε T, ← Category.id_comp (ε T), h0, zero_comp, comp_zero]
    exact hT.id_ne_zero (id_ne_zero_of_bijective_algebraMap hC)
      (id_ne_zero_of_bijective_algebraMap hD) h1
  have h1 : ribbonDim θE (T.obj (X, Y)) =
      (ribbonScalarDim k θ X * ribbonScalarDim k θ' Y) • 𝟙 (𝟙_ E) := by
    have h2 := ribbonTrace_map_prod T hb θ θ' θE hθ (𝟙 X) (𝟙 Y)
    rw [show T.map (Prod.mkHom (𝟙 X) (𝟙 Y)) = 𝟙 (T.obj (X, Y)) from T.map_id (X, Y)] at h2
    have hx : ribbonTrace θ (𝟙 X) = ribbonScalarDim k θ X • 𝟙 (𝟙_ C) :=
      (endScalar_smul_id_eq hC _).symm
    have hy : ribbonTrace θ' (𝟙 Y) = ribbonScalarDim k θ' Y • 𝟙 (𝟙_ D) :=
      (endScalar_smul_id_eq hD _).symm
    unfold ribbonDim
    rw [h2, hx, hy, hT.isBilinear.map_smul_id_smul_id, Linear.smul_comp, Linear.comp_smul]
    exact congrArg _ ((congrArg (ε T ≫ ·) (Category.id_comp (η T))).trans
      (Functor.Monoidal.ε_η T))
  unfold ribbonScalarDim
  rw [h1]
  exact endScalar_smul_id k hne _

end Scalar

section GaussSum

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] [RightRigidCategory E]
  {T : C × D ⥤ E} [T.Monoidal] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θE : 𝟭 E ≅ 𝟭 E}

omit [BraidedCategory C] [RightRigidCategory C] [BraidedCategory D] [RightRigidCategory D]
  [MonoidalCategory E] [BraidedCategory E] [RightRigidCategory E] [T.Monoidal] in
/-- Twists multiply on the bijection of simple classes. -/
theorem IsDeligneProduct.twistScalar_simpleEquiv [AdmitsMultifusion k C] [AdmitsMultifusion k D]
    (hT : IsDeligneProduct k T) (hθ : IsProdTwist T θ θ' θE)
    (a : SimpleClass C) (b : SimpleClass D) :
    twistScalar k θE (hT.simpleEquiv (a, b)).rep = twistScalar k θ a.rep * twistScalar k θ' b.rep :=
  (twistScalar_eq_of_iso k θE (hT.simpleEquivRepIso (a, b))).trans
    (twistScalar_map_prod hT hθ (AdmitsLocallyFinite.bijective_algebraMap_end k a.rep)
      (AdmitsLocallyFinite.bijective_algebraMap_end k b.rep))

/-- Ribbon dimensions multiply on the same bijection of simple classes. -/
theorem IsDeligneProduct.ribbonScalarDim_simpleEquiv [AdmitsFusion k C] [AdmitsFusion k D]
    (hT : IsDeligneProduct k T) (hb : IsProdBraided T) (hθ : IsProdTwist T θ θ' θE)
    (a : SimpleClass C) (b : SimpleClass D) :
    ribbonScalarDim k θE (hT.simpleEquiv (a, b)).rep =
      ribbonScalarDim k θ a.rep * ribbonScalarDim k θ' b.rep :=
  (ribbonScalarDim_eq_of_iso k θE (hT.simpleEquivRepIso (a, b))).trans
    (ribbonScalarDim_map_prod hT hb hθ AdmitsTensor.unit_scalars AdmitsTensor.unit_scalars a.rep b.rep)

/-- **Simple objects of a Deligne product.**  Let a monoidal functor `T : C × D ⥤ E` exhibit `E`
as the Deligne product of two braided fusion categories `C` and `D` over an algebraically closed
field, compatibly with the braidings and with automorphisms `θ`, `θ'`, `θE` of the identity
functors.  Then a sum over the classes of simple objects of `E` of a function of the twist and
the dimension is the double sum, over the classes of simple objects of `C` and `D`, of the
function of the products of the twists and of the dimensions. -/
theorem finsum_twistScalar_ribbonScalarDim_eq_sum_of_isDeligneProduct {M : Type*}
    [AddCommMonoid M] [AdmitsFusion k C] [AdmitsFusion k D] [Fintype (SimpleClass C)]
    [Fintype (SimpleClass D)] (hT : IsDeligneProduct k T) (hb : IsProdBraided T)
    (hθ : IsProdTwist T θ θ' θE)
    (F : k → k → M) :
    ∑ᶠ e : SimpleClass E, F (twistScalar k θE e.rep) (ribbonScalarDim k θE e.rep) =
      ∑ a : SimpleClass C, ∑ b : SimpleClass D,
        F (twistScalar k θ a.rep * twistScalar k θ' b.rep)
          (ribbonScalarDim k θ a.rep * ribbonScalarDim k θ' b.rep) := by
  rw [← finsum_comp_equiv hT.simpleEquiv, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hT.twistScalar_simpleEquiv hθ, hT.ribbonScalarDim_simpleEquiv hb hθ]

/-- The signed moment factors at every integer exponent. The cases zero and
±1 give the premodular dimension and the two ordinary Gauss sums. -/
theorem IsDeligneProduct.finsum_twistScalar_zpow_mul_sq [AdmitsFusion k C] [AdmitsFusion k D]
    (hT : IsDeligneProduct k T) (hb : IsProdBraided T) (hθ : IsProdTwist T θ θ' θE) (n : ℤ) :
    (∑ᶠ e : SimpleClass E, twistScalar k θE e.rep ^ n * ribbonScalarDim k θE e.rep ^ 2) =
      (∑ᶠ a : SimpleClass C, twistScalar k θ a.rep ^ n * ribbonScalarDim k θ a.rep ^ 2) *
      (∑ᶠ b : SimpleClass D, twistScalar k θ' b.rep ^ n * ribbonScalarDim k θ' b.rep ^ 2) := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  have : Finite (SimpleClass D) := SimpleClass.finite_of_admits k D
  let := Fintype.ofFinite (SimpleClass C)
  let := Fintype.ofFinite (SimpleClass D)
  rw [finsum_twistScalar_ribbonScalarDim_eq_sum_of_isDeligneProduct hT hb hθ
      (fun t d => t ^ n * d ^ 2),
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_zpow, mul_pow, mul_mul_mul_comm]

/-- **Gauss sums of a Deligne product.**  Let `C`, `D` and `E` be pre-modular categories over an
algebraically closed field, with twists `θ`, `θ'` and `θE`, and let a monoidal functor
`T : C × D ⥤ E` exhibit `E` as the Deligne product of `C` and `D`, compatibly with the
braidings and with the twists.  Then each Gauss sum of `E` is the product of the corresponding
Gauss sums of `C` and `D`. -/
theorem gaussSum_eq_mul_of_isDeligneProduct (hC : IsPremodular k θ) (hD : IsPremodular k θ')
    (hE : IsPremodular k θE) (hT : IsDeligneProduct k T) (hb : IsProdBraided T)
    (hθ : IsProdTwist T θ θ' θE)
    (ε : ℤˣ) : gaussSum k θE ε = gaussSum k θ ε * gaussSum k θ' ε := by
  have := hC.1
  have := hD.1
  rw [gaussSum, gaussSum, gaussSum, ite_eq_left hC, ite_eq_left hD, ite_eq_left hE]
  exact hT.finsum_twistScalar_zpow_mul_sq hb hθ ε

/-- **The dimension of a Deligne product.**  Under the hypotheses of
`CatLib.TensorCategory.gaussSum_eq_mul_of_isDeligneProduct`, the dimension of `E`, the sum of the squares of
the dimensions of its simple objects, is the product of the dimensions of `C` and `D`. -/
theorem premodularDim_eq_mul_of_isDeligneProduct (hC : IsPremodular k θ)
    (hD : IsPremodular k θ') (hE : IsPremodular k θE) (hT : IsDeligneProduct k T)
    (hb : IsProdBraided T)
    (hθ : IsProdTwist T θ θ' θE) :
    premodularDim k θE = premodularDim k θ * premodularDim k θ' := by
  have := hC.1
  have := hD.1
  rw [hC.premodularDim_eq, hD.premodularDim_eq, hE.premodularDim_eq]
  simpa only [premodularDimAux, zpow_zero, one_mul] using hT.finsum_twistScalar_zpow_mul_sq hb hθ 0

end GaussSum

end CatLib.TensorCategory
