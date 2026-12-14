import CatLib.Modular.WZW.FromBalancing

/-! # WZW modularity from the ambient tensor decompositions -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CatLib CatLib.WZW
noncomputable section
variable (t : DynkinType) (k : ℕ)
  {C : Type 1} [Category.{0} C] [Abelian C] [Linear ℂ C] [LocallyFinite ℂ C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {Λ : Type} {r : RibbonStructure C}
  (d : AlcoveData r Λ) [HasFiniteBiproducts d.family.FullSubcategory] [d.family.IsMonoidal]
  (h : d.Labels) (hd : ∀ {X : C}, d.tilting X → d.tilting (ᘁX) ∧ d.tilting Xᘁ)
  (e : Subtype d.inside ≃ Weight t k)
  (twist : ∀ i : Subtype d.inside, r.θ.hom.app (d.T i) = (e i).twist • 𝟙 (d.T i))
  (dim : ∀ i : Subtype d.inside, (r.trace (𝟙 (d.T i))).asHom = ((e i).qdim : ℂ) • 𝟙 (𝟙_ C))
  (split : ∀ a b, TensorSplit t k r (fun c => d.T (e.symm c)) a b)

example : ModularTensorCategory ℂ d.Quotient :=
  modularOfBalancing t k d h hd e twist dim split

example (i j : Weight t k) :
    letI := modularOfBalancing t k d h hd e twist dim split
    let f := simpleEquiv t k d h e
    t.normalizedS k (Weight.vacuum t k) (Weight.vacuum t k) *
      (RibbonCategory.ribbon (C := d.Quotient)).sMatrix ℂ (f i) (f j) =
        t.normalizedS k i j :=
  congrFun (congrFun (normalizedS_ofBalancing t k d h hd e twist dim split) i) j

#print axioms RibbonStructure.trace_twist_split
#print axioms hopfLink_of_split
#print axioms modularOfBalancing
#print axioms normalizedS_ofBalancing
