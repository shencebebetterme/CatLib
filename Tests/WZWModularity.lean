import CatLib.Modular.WZW.Modularity

/-! # From scaled Hopf traces to a categorical S-matrix on the level lattice -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CatLib CatLib.WZW
open CatLib.LieTheory.Affine CatLib.AlternatingFourier

noncomputable section
variable {C : Type 1} [Category.{0} C] [Abelian C] [Linear ℂ C] [LocallyFinite ℂ C]
    [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [MonoidalPreadditive C]
    [MonoidalLinear ℂ C] {Λ : Type} {r : RibbonStructure C}
    {ι M V : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup V] [Module ℝ V]
    {P : RootPairing ι ℝ M V} [P.IsRootSystem] [Finite ι] [Nonempty ι]
    [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    (F : LevelForm P) (b : P.Base) (κ : ℕ) (hκ : 0 < κ)
    [Fintype (Weyl P)] [Fintype (F.GroupAt κ)]
    (d : AlcoveData r Λ) [HasFiniteBiproducts d.family.FullSubcategory]
    [d.family.IsMonoidal] (h : d.Labels)
    (hd : ∀ {X : C}, d.tilting X → d.tilting (ᘁX) ∧ d.tilting Xᘁ)
    (e : Subtype d.inside ≃ Interior P b F.lattice κ) (m : ℕ) (a : ℂ)
    (trace : ∀ i j : Subtype d.inside,
      a • (r.trace (doubleBraiding (d.T i) (d.T j)).hom).asHom =
        F.matrix b κ m (e i) (e j) • 𝟙 (𝟙_ C))

example : ModularTensorCategory ℂ d.Quotient := F.modular b κ hκ d h hd e m a trace

example (i j : Subtype d.inside) :
    letI := F.modular b κ hκ d h hd e m a trace
    a * (RibbonCategory.ribbon (C := d.Quotient)).sMatrix ℂ
      (d.simpleEquiv h i) (d.simpleEquiv h j) =
      weylScale (F.GroupAt κ) m *
        ∑ w : Weyl P, sign P w * Complex.exp ((F.form (w.val (e i).val) (e j).val / κ : ℝ)
          * (2 * (Real.pi : ℂ) * Complex.I)) :=
  (congrFun (congrFun (F.normalizedS_eq b κ hκ d h hd e m a trace) i) j).trans
    (F.matrix_apply b κ m (e i) (e j))

#print axioms CatLib.AlcoveData.isModular_of_trace
#print axioms CatLib.WZW.LevelForm.modular
#print axioms CatLib.WZW.LevelForm.normalizedS_eq
