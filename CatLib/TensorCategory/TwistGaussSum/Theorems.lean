/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.Modular.Cyclotomic
public import CatLib.TensorCategory.DeligneProductPremodular.Properties
public import CatLib.TensorCategory.ModularGaussSum
public import CatLib.TensorCategory.ProdTwist

@[expose] public section
open CatLib
/-!
# Twists and Gauss sums of pre-modular categories: proof

Proof of the statement of `CatLib.TensorCategory.TwistGaussSum.Statements`.  Each of the four parts is
a lemma of `CatLib.TensorCategory`: the Gauss sums of a Deligne product
(`CatLib.TensorCategory.gaussSum_eq_mul_of_isDeligneProduct`), Vafa's theorem
(`CatLib.TensorCategory.IsPremodular.isOfFinOrder_twistScalar`), the cyclotomicity of the dimensions of the
simple objects and hence of the Gauss sums (`CatLib.TensorCategory.IsPremodular.gaussSum_mem_maxCyclotomic`),
the action of the complex conjugation on the Gauss sums
(`CatLib.TensorCategory.IsPremodular.cyclotomicConj_gaussSum`), and the two relations of the Gauss sums of a
modular category with its global dimension and with each other
(`CatLib.TensorCategory.IsModular.globalDim_eq_gaussSum_mul_gaussSum`,
`CatLib.TensorCategory.IsModular.isOfFinOrder_gaussSum_div_gaussSum`).
-/

universe w v u₁ u₂ u₃

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

/-- Basic properties of twists and Gauss sums of a pre-modular category over an algebraically closed
field of characteristic zero.

Route: the source gives no proof of Proposition 6.7 and refers to Section 3.1 of Bakalov and
Kirillov. Part (i) is `CatLib.TensorCategory.gaussSum_eq_mul_of_isDeligneProduct`, whose hypothesis on the twist
of the product is `CatLib.TensorCategory.IsProdTwist` unfolded: the Deligne product is again a pre-modular
category (`CatLib.TensorCategory.isPremodular_of_isDeligneProduct`), and its simple objects are the images
`T (X, Y)` of pairs of simple objects, with twist and dimension the products
(`CatLib.TensorCategory.twistScalar_map_prod`, `CatLib.TensorCategory.ribbonScalarDim_map_prod`). Part (ii): the twists have
finite order by the theorem of Anderson, Moore and Vafa
`CatLib.TensorCategory.IsPremodular.isOfFinOrder_twistScalar` (from their equations `CatLib.TensorCategory.amv_equation`),
and the Gauss sums are cyclotomic by `CatLib.TensorCategory.IsPremodular.gaussSum_mem_maxCyclotomic`. Part
(iii): `CatLib.TensorCategory.IsModular.globalDim_eq_gaussSum_mul_gaussSum`, from the relation of EGNO
Proposition 8.15.4, and `CatLib.TensorCategory.IsPremodular.cyclotomicConj_gaussSum`: the complex conjugation
inverts the roots of unity (`cyclotomicConj.apply_eq_inv`) and fixes the dimensions
(`CatLib.TensorCategory.IsPremodular.cyclotomicConj_ribbonScalarDim`). Part (iv) is
`CatLib.TensorCategory.IsModular.isOfFinOrder_gaussSum_div_gaussSum`, from the determinants of the relations of
the modular group and part (ii). Departures: the source takes from the literature that the
dimensions of the simple objects lie in the cyclotomic field; here
`CatLib.TensorCategory.IsPremodular.ribbonScalarDim_mem_maxCyclotomic` proves it by viewing a simple object as a
simple object of the Drinfeld centre (`CatLib.TensorCategory.scalarDim_mem_maxCyclotomic`), a modular category,
whose S-matrix is cyclotomic by the Galois argument of Ng and Schauenburg on the projective
representation of the modular group (`CatLib.TensorCategory.IsModular.sMatrix_mem_adjoin`,
`ModularData.mem_of_trace_families`); and the conjugation of the Gauss sums is proved for every
pre-modular category, not only for modular ones. -/
theorem twist_gaussSum_properties_proved
    {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C]
    {C' : Type u₂} [Category.{v} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
    [BraidedCategory C'] [RightRigidCategory C']
    {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    [BraidedCategory E] [RightRigidCategory E]
    (θ : 𝟭 C ≅ 𝟭 C) (θ' : 𝟭 C' ≅ 𝟭 C') (θE : 𝟭 E ≅ 𝟭 E) (T : C × C' ⥤ E) [T.Monoidal]
    (hθ : IsPremodular k θ) :
    (IsPremodular k θ' → IsDeligneProduct k T → IsProdBraided T →
      IsProdTwist T θ θ' θE →
      IsPremodular k θE ∧
        gaussSum k θE 1 = gaussSum k θ 1 * gaussSum k θ' 1 ∧
        gaussSum k θE (-1) = gaussSum k θ (-1) * gaussSum k θ' (-1)) ∧
    ((∀ X : SimpleClass C, IsOfFinOrder (twistScalar k θ X.rep)) ∧
      gaussSum k θ 1 ∈ maxCyclotomic k ∧ gaussSum k θ (-1) ∈ maxCyclotomic k) ∧
    (IsModular k θ →
      globalDim k C = gaussSum k θ 1 * gaussSum k θ (-1) ∧
      (∃ z : maxCyclotomic k,
        (z : k) = gaussSum k θ 1 ∧ (cyclotomicConj k z : k) = gaussSum k θ (-1)) ∧
      IsOfFinOrder (gaussSum k θ 1 / gaussSum k θ (-1))) := by
  refine ⟨fun hθ' hT hB hθE => ?_, ⟨fun X => hθ.isOfFinOrder_twistScalar k X,
    hθ.gaussSum_mem_maxCyclotomic k 1, hθ.gaussSum_mem_maxCyclotomic k (-1)⟩, fun h => ?_⟩
  · have hE := isPremodular_of_isDeligneProduct hθ hθ' hT hB hθE
    exact ⟨hE, gaussSum_eq_mul_of_isDeligneProduct hθ hθ' hE hT hB hθE 1,
      gaussSum_eq_mul_of_isDeligneProduct hθ hθ' hE hT hB hθE (-1)⟩
  · exact ⟨h.globalDim_eq_gaussSum_mul_gaussSum k,
      ⟨⟨gaussSum k θ 1, hθ.gaussSum_mem_maxCyclotomic k 1⟩, rfl,
        hθ.cyclotomicConj_gaussSum k 1 rfl⟩,
      h.isOfFinOrder_gaussSum_div_gaussSum k⟩

end CatLib.TensorCategory
