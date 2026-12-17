/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:18:28 +08:00
-/
module

public import CatLib.FusionCategory.Grading.GaloisGrading
public import CatLib.FusionCategory.Grading.MoritaExtension
public import CatLib.FusionCategory.Grading.SolvableExtension

/-! # Graded Morita partners from central Galois algebras

The neutral part of the grading of the bimodule category identifies
with the tensor category of right modules for the central algebra.
Thus one can use the actual de-equivariantization tensor product as
the base of the graded extension.
-/

@[expose] public section
noncomputable section
namespace CatLib.GaloisAlgebra
open CategoryTheory Limits MonoidalCategory CentralMonObj
open scoped CentralMonObj Classical
attribute [local instance] Abelian.hasFiniteBiproducts FusionGrading.neutralFusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

universe u v w
variable (k : Type w) [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [FusionCategory k C]
    (A : Mon C) [CentralMonObj A.X]

omit [IsAlgClosed k] in
/-- Identify an arbitrary full monoidal presentation of the neutral
subcategory with the central right modules, respecting the given scalars. -/
private theorem rightModulePresentation [Preadditive (Bimod A A)] [Linear k (Bimod A A)]
    [(Bimod.forget A (B := A)).Linear k]
    (P : ObjectProperty (Bimod A A)) [P.IsMonoidal] (h : P = inducedLeft A) :
    ∃ e : RightModules A.X ≌ P.FullSubcategory, Nonempty e.functor.Monoidal ∧
      e.functor.Linear k := by
  subst P
  refine ⟨(inducedLeftEquivalence A).symm, ⟨inferInstanceAs
    (Monoidal.equivalenceTransported (inducedLeftEquivalence A)).inverse.Monoidal⟩,?_⟩
  constructor
  intro M N f r
  apply ObjectProperty.hom_ext
  apply Bimod.hom_ext
  change (r • f).f = (Bimod.forget A (B := A)).map (r • (toBimod A).map f)
  rw [Functor.map_smul]
  rfl

variable {G : Type*} [Group G] [Finite G] (ρ : G →* End A)
    [IsIso (canonicalMap A ρ)] [central : IsCentralAction A ρ]

include ρ central in
/-- The Morita dual attached to a connected separable central Galois
algebra is a faithful extension of its category of right modules. -/
theorem exists_graded_partner (sep : IsSeparableAlgebraObject A.X)
    (connected : Module.finrank k (𝟙_ C ⟶ A.X) = 1)
    {E : Type*} [Category* E] [FusionCategory k E] (e : E ≌ RightModules A.X)
    [e.functor.Monoidal] [e.functor.Linear k] :
    ∃ B : FusionModel.{max u v,v,w} k,
      HaveEquivalentCenters k C B.carrier ∧
      letI := SimpleClass.fintype k B.carrier
      ∃ δ : FusionGrading k B.carrier G, δ.IsFaithful ∧
        ∃ t : E ≌ δ.Component 1, Nonempty t.functor.Monoidal ∧ t.functor.Linear k := by
  have := RightModules.simple_regular_of_finrank_one k A.X
    (RightModules.semisimple_of_fusion k sep _) connected
  have : Nonempty (SimpleClass (RightModules A.X)) := ⟨SimpleClass.of (RightModules.regular A.X)⟩
  have irr := RightModules.indecomposable_of_separable_of_finrank_one k A.X sep connected
  let := bimoduleFusion k A sep irr
  let := (bimoduleFusion k A sep irr).rigid
  let := (bimoduleFusion k A sep irr).monoidalPreadditive
  let := SimpleClass.fintype k (Bimod A A)
  have := bimoduleForgetLinear k A sep irr
  obtain ⟨δ,surj,deg⟩ := exists_faithful_grading k A sep irr ρ central
  have eq : δ.component k (Bimod A A) 1 = inducedLeft A :=
    funext fun X => propext ((deg 1 X).trans (isDegree_one A ρ X))
  obtain ⟨t,⟨_⟩,_⟩ := rightModulePresentation k A _ eq
  let B : FusionModel.{max u v,v,w} k :=
    { carrier := Bimod A A, fusion := bimoduleFusion k A sep irr }
  exact ⟨B,HaveEquivalentCenters.ofLinear (bimoduleCenterEquivalence k A sep irr).symm,
    δ,surj,e.trans t,⟨inferInstanceAs (e.functor ⋙ t.functor).Monoidal⟩,
    inferInstanceAs ((e.functor ⋙ t.functor).Linear k)⟩

end CatLib.GaloisAlgebra
