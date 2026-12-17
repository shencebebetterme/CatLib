/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:55:50 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Sphericalization.BalancedRigid
public import CatLib.FusionCategory.Center.Semisimplicity
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! # The signed spherical fusion category, allowing non-self-dual simple objects -/

@[expose] public section
noncomputable section
namespace CatLib.BalancedCover

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CatLib
open CatLib.FusionCenter
open CatLib.SphericalCover (fourthSquare diagramEquivalence signedSimpleEquiv signedRepIso
  uniform involution ofInvolution_involution isoMk hom_iff signScalar uniform_involution exists_uniform_iso)
set_option backward.isDefEq.respectTransparency false
variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

attribute [local instance] Abelian.hasFiniteBiproducts monoidal coverRigid abelian forgetMonoidal

theorem coverMonoidalPreadditive : MonoidalPreadditive (Cover C) :=
  monoidalPreadditive_of_faithful (SphericalCover.forget (fourthSquare (comparison (C := C))))

attribute [local instance] coverMonoidalPreadditive

/-- An equivariant extension problem splits into its positive and negative parts. -/
theorem coverInjective (A : Cover C) : Injective A := by
  let E := diagramEquivalence (comparison (C := C))
  let J := E.inverse.obj A
  let I (X : C) : Injective X := by
    let := FusionCategory.projective ℂ X
    exact injective_of_projective X
  let : Injective J := by
    constructor
    intro X Y f g _
    let u : Y ⟶ J := Discrete.natTrans fun i => Injective.factorThru (f.app i) (g.app i)
    exact ⟨u, NatTrans.ext (funext fun i => Injective.comp_factorThru (f.app i) (g.app i))⟩
  exact Injective.of_iso (E.counitIso.app A) (Injective.injective_of_adjoint E.symm.toAdjunction J)

/-- Forgetting a lift preserves finite limits and colimits because every short
exact sequence in the cover splits. -/
theorem forgetExact : PreservesFiniteLimits (SphericalCover.forget (fourthSquare (comparison (C := C)))) ∧
    PreservesFiniteColimits (SphericalCover.forget (fourthSquare (comparison (C := C)))) := by
  let F := SphericalCover.forget (fourthSquare (comparison (C := C)))
  apply ((Functor.exact_tfae F).out 1 4).mp
  intro S hs
  let := coverInjective C S.X₁
  exact (hs.splittingOfInjective.map F).shortExact

/-- A complex fusion category has a fusion category of normalized lifts. -/
theorem coverFusion : IsFusionCategory ℂ (Cover C) := by
  let F := SphericalCover.forget (fourthSquare (comparison (C := C)))
  let : PreservesFiniteLimits F := (forgetExact C).1
  let : PreservesFiniteColimits F := (forgetExact C).2
  let : LocallyFinite ℂ (Cover C) := {
    finite_length := finiteLength_of_faithful_exact ℂ F
    hom_finite X Y := inferInstanceAs (FiniteDimensional ℂ (X ⟶ Y)) }
  let : MonoidalLinear ℂ (Cover C) := MonoidalLinear.ofFaithful ℂ F
  let : IsMultitensorCategory ℂ (Cover C) := {}
  let : Abelian (SphericalCover (fourthSquare (comparison (C := C)))) := abelian C
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let : Finite (SimpleClass (Cover C)) := Finite.of_equiv (Bool × SimpleClass C)
    (signedSimpleEquiv (comparison (C := C)))
  apply IsFusionCategory.ofSemisimple ℂ _ (fun X =>
    semisimple_of_injectives (coverInjective C) (LocallyFinite.finite_length (k := ℂ) X))
  let U := 𝟙_ (Cover C)
  have scalar (r : ℂ) : ((algebraMap ℂ (End U) r).asHom).1 =
      (algebraMap ℂ (End (𝟙_ C)) r).asHom := rfl
  have hb := IsTensorCategory.unit_scalars (k := ℂ) (C := C)
  constructor
  · intro r s hrs
    apply hb.injective
    exact End.ext ((scalar r).symm.trans ((congrArg (fun z : End U => z.asHom.1) hrs).trans (scalar s)))
  · intro f
    obtain ⟨r, hr⟩ := hb.surjective (End.of f.asHom.1)
    exact ⟨r, End.ext (Subtype.ext ((scalar r).trans (congrArg End.asHom hr)))⟩

attribute [local instance] coverFusion

/-- The chosen fusion structure on the cover with both dual-pair branches. -/
abbrev coverFusionCategory : FusionCategory ℂ (Cover C) :=
  FusionCategory.ofExisting ℂ (Cover C)

/- Open this scope to work on the cover with the chosen fusion category and
its original abelian and monoidal structures, including in diagrams where
the ambient abelian structure is fixed explicitly. -/
namespace Cover
attribute [scoped instance] monoidal abelian coverRigid coverMonoidalPreadditive coverFusion coverFusionCategory
end Cover


/-- The pivotal dimension upstairs is the scalar quantum dimension
of the chosen lift downstairs. -/
theorem coverPivotal_dimension (A : Cover C) :
    pivotalDimension ℂ (coverPivotal C) A = quantumDimension ℂ A.lift.1.hom := by
  let e := TensorCategory.unitEndEquiv (C := C) (k := ℂ)
  let E := TensorCategory.unitEndEquiv (C := Cover C) (k := ℂ)
  have val (z : ℂ) : (E z).asHom.1 = (e z).asHom := rfl
  change E.symm ((coverPivotal C).dim A) = e.symm (leftQuantumTrace A.lift.1.hom)
  apply e.injective
  rw [AlgEquiv.apply_symm_apply]
  apply End.ext
  rw [← val, AlgEquiv.apply_symm_apply]
  exact coverPivotal_dim_val C A



/-- The dual of a uniform lift carries the same sign on the dual object. -/
def uniformDual (b : Bool) (X : C) :
    uniform (comparison (C := C)) b (Xᘁ : C) ≅ rightDual C (uniform comparison b X) := by
  let j := comparison (C := C)
  let A := uniform j b (Xᘁ : C)
  let B := rightDual C (uniform j b X)
  apply isoMk (X := A) (Y := B) (Iso.refl (Xᘁ : C))
  apply (hom_iff j (X := A) (Y := B) _).mpr
  have eq : involution j B = rightAdjointMate (involution j (uniform j b X)) :=
    ofInvolution_involution ..
  rw [eq, show involution j A = _ from uniform_involution j b (Xᘁ : C), uniform_involution]
  have hm : rightAdjointMate (signScalar b • 𝟙 X) =
      signScalar b • rightAdjointMate (𝟙 X) := by simp [rightAdjointMate]
  change 𝟙 _ ≫ rightAdjointMate (signScalar b • 𝟙 X) = (signScalar b • 𝟙 (Xᘁ : C)) ≫ 𝟙 _
  rw [hm, rightAdjointMate_id, Category.id_comp, Category.comp_id]

private theorem dimension_uniform (b : Bool) (X : C) :
    pivotalDimension ℂ (coverPivotal C) (uniform comparison b X) =
      signScalar b * quantumDimension ℂ (comparison.hom.app X) := by
  rw [coverPivotal_dimension, SphericalCover.uniform_component]
  exact map_smul (quantumDimensionLinear ℂ _) _ _

/-- The tautological pivotal structure has equal dimensions on duals, including
pairs of nonisomorphic simples. -/
theorem coverPivotal_spherical : (coverPivotal C).IsSpherical := by
  let p := coverPivotal C
  let j := comparison (C := C)
  let : Abelian (SphericalCover (fourthSquare j)) := abelian C
  have iso {A B : Cover C} (e : A ≅ B) : pivotalDimension ℂ p A = pivotalDimension ℂ p B :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := Cover C)).symm (pivotalDimension_iso p e)
  have simpleCase (S : Cover C) [Simple S] : pivotalDimension ℂ p S = pivotalDimension ℂ p (Sᘁ : Cover C) := by
    let : Simple S.obj := SphericalCover.simple_underlying j S
    obtain ⟨b, ⟨e⟩⟩ := exists_uniform_iso j S
    have base : quantumDimension ℂ (j.hom.app S.obj) = quantumDimension ℂ (j.hom.app (S.objᘁ : C)) := by
      rw [show j.hom.app (S.objᘁ : C) = _ from comparison_mate S.obj]
      exact congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (balanced_simple S.obj)
    exact (iso e).trans (((dimension_uniform C b S.obj).trans
      ((congrArg (signScalar b * ·) base).trans (dimension_uniform C b (S.objᘁ : C)).symm)).trans
      (iso (uniformDual C b S.obj ≪≫ dualIso e)))
  intro A
  obtain ⟨n, V, hV, ⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := ℂ) A
  let (i : Fin n) : Simple (V i) := hV i
  apply (TensorCategory.unitEndEquiv (k := ℂ) (C := Cover C)).symm.injective
  change pivotalDimension ℂ p A = pivotalDimension ℂ p (Aᘁ : Cover C)
  rw [iso e, iso ((dualIso e).symm ≪≫ rightDualBiproductIso V),
    pivotalDimension_biproduct, pivotalDimension_biproduct]
  exact Finset.sum_congr rfl fun i _ => simpleCase (V i)

end CatLib.BalancedCover

-- Historical declaration names used by the paper readers.
namespace CatLib.RankFour.DualPairCover
export CatLib.BalancedCover (coverMonoidalPreadditive coverInjective forgetExact coverFusion
  coverFusionCategory coverPivotal_dimension uniformDual coverPivotal_spherical)
namespace Cover
attribute [scoped instance] monoidal abelian coverRigid coverMonoidalPreadditive coverFusion coverFusionCategory
end Cover
end CatLib.RankFour.DualPairCover
