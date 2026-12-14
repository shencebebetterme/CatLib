module

public import CatLib.Modular.WZW.KacPeterson
public import CatLib.Modular.WZW.Modularity

/-! # The WZW modularity criterion for a tilting category

For every finite type and level, the Weyl sum is invertible. Consequently
the only numerical input here is a common scalar and the formula for
traces of double braidings in the starting category. The quotient,
its ribbon structure, the list of simples, and modularity follow.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (t : DynkinType) (k : ℕ)
  {C : Type 1} [Category.{0} C] [Abelian C] [Linear ℂ C] [LocallyFinite ℂ C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {Λ : Type} {r : RibbonStructure C}
  (d : AlcoveData r Λ) [HasFiniteBiproducts d.family.FullSubcategory] [d.family.IsMonoidal]
  (h : d.Labels) (hd : ∀ {X : C}, d.tilting X → d.tilting (ᘁX) ∧ d.tilting Xᘁ)
  (e : Subtype d.inside ≃ Weight t k) (a : ℂ)
  (trace : ∀ i j : Subtype d.inside,
    a • (r.trace (doubleBraiding (d.T i) (d.T j)).hom).asHom =
      t.normalizedS k (e i) (e j) • 𝟙 (𝟙_ C))

/-- Modularity of a tilting trace quotient satisfying the WZW Hopf link formula. -/
@[instance_reducible] def modularOfAlcove : ModularTensorCategory ℂ d.Quotient := by
  letI : Finite (Subtype d.inside) := Finite.of_equiv _ e.symm
  letI := d.ribbonFusion h hd
  exact ModularFusionCategory.ofModular ℂ
    (d.isModular_of_trace h hd e a _ trace (t.normalizedS_isUnit k))

/-- Simple classes of the quotient are indexed by the integrable weights. -/
def simpleEquiv : Weight t k ≃ SimpleClass d.Quotient :=
  e.symm.trans (d.simpleEquiv h)

/-- The normalized categorical matrix is the Kac–Peterson matrix on the nose
in the order `simpleEquiv`. -/
theorem normalizedS_eq :
    letI := modularOfAlcove t k d h hd e a trace
    let f := simpleEquiv t k d h e
    a • ((RibbonCategory.ribbon (C := d.Quotient)).sMatrix ℂ).submatrix f f =
      t.normalizedS k := by
  let := modularOfAlcove t k d h hd e a trace
  let : Finite (Subtype d.inside) := Finite.of_equiv _ e.symm
  have hS := d.smul_sMatrix_eq h hd a ((t.normalizedS k).submatrix e e) trace
  ext i j
  have hx := congrFun (congrFun hS (e.symm i)) (e.symm j)
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, e.apply_symm_apply] at hx
  exact hx

end CatLib.WZW
