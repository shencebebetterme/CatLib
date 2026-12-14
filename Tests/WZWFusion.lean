import CatLib.Modular.WZW.Fusion

/-! # Categorical consequences of the WZW Hopf-link formula -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CatLib CatLib.WZW
noncomputable section
variable (t : DynkinType) (k : ℕ)

section General
variable {D : Type*} [Category* D] [FusionCategory ℂ D] [BraidedCategory D]
  (r : RibbonStructure D) (e : Weight t k ≃ SimpleClass D)
  (unit : e (Weight.vacuum t k) = fusionUnitClass ℂ)
  (s : ℂ) (link : ∀ i j, s * r.sMatrix ℂ (e i) (e j) = t.normalizedS k i j)

example (i j l : Weight t k) :
    t.verlinde k i j l = (Module.finrank ℂ ((e l).rep ⟶ (e i).rep ⊗ (e j).rep) : ℂ) :=
  t.categorical_verlinde k r e unit s link i j l

example (i : Weight t k) : e (t.charge k i) = fusionDualClass ℂ (e i) :=
  t.categorical_charge k r e unit s link i
end General

section Tilting
variable {C : Type 1} [Category.{0} C] [Abelian C] [Linear ℂ C] [LocallyFinite ℂ C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {Λ : Type} {r : RibbonStructure C}
  (d : AlcoveData r Λ) [HasFiniteBiproducts d.family.FullSubcategory] [d.family.IsMonoidal]
  (h : d.Labels) (hd : ∀ {X : C}, d.tilting X → d.tilting (ᘁX) ∧ d.tilting Xᘁ)
  (e : Subtype d.inside ≃ Weight t k)
  (unit : d.T (e.symm (Weight.vacuum t k)) ≅ 𝟙_ C)
  (s : ℂ)
  (trace : ∀ i j : Subtype d.inside,
    s • (r.trace (doubleBraiding (d.T i) (d.T j)).hom).asHom =
      t.normalizedS k (e i) (e j) • 𝟙 (𝟙_ C))

example (a b c : Weight t k) :
    t.verlinde k a b c =
      (Module.finrank ℂ (d.line h (e.symm c) ⟶
        d.line h (e.symm a) ⊗ d.line h (e.symm b)) : ℂ) :=
  verlinde_finrank t k d h hd e unit s trace a b c

example (a : Weight t k) :
    (r.trace (𝟙 (d.T (e.symm a)))).asHom = (a.qdim : ℂ) • 𝟙 (𝟙_ C) :=
  tilting_qdim t k d h hd e unit s trace a
end Tilting

#print axioms DynkinType.categorical_verlinde
#print axioms DynkinType.categorical_qdim
#print axioms simpleEquiv_charge
#print axioms tilting_qdim
#print axioms verlinde_finrank
#print axioms verlinde_nat
