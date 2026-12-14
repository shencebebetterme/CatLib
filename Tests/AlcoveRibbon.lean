import CatLib.TensorCategory.Ribbon.AlcoveRibbon

/-! # Categorical Hopf links on a tilting quotient -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CatLib

noncomputable section
variable {C : Type 1} [Category.{0} C] [Abelian C] [Linear ℂ C] [LocallyFinite ℂ C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {Λ : Type} {r : RibbonStructure C} (d : AlcoveData r Λ)
  [HasFiniteBiproducts d.family.FullSubcategory] [d.family.IsMonoidal]
  [Finite (Subtype d.inside)] (h : d.Labels)
  (hd : ∀ {X : C}, d.tilting X → d.tilting (ᘁX) ∧ d.tilting Xᘁ)

example : RibbonFusionCategory ℂ d.Quotient := d.ribbonFusion h hd

example (M : Matrix (Subtype d.inside) (Subtype d.inside) ℂ)
    (trace : ∀ i j : Subtype d.inside,
      (r.trace (doubleBraiding (d.T i) (d.T j)).hom).asHom = M i j • 𝟙 (𝟙_ C)) :
    letI := d.ribbonFusion h hd
    ((RibbonCategory.ribbon (C := d.Quotient)).sMatrix ℂ).submatrix
      (d.simpleEquiv h) (d.simpleEquiv h) = M :=
  d.sMatrix_eq h hd M trace

#print axioms CatLib.AlcoveData.ribbonFusion
#print axioms CatLib.AlcoveData.sMatrix_eq
