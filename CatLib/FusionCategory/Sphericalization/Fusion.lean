/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Sphericalization.Rigid
public import CatLib.FusionCategory.Center.Semisimplicity
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! # The signed spherical fusion category of self-dual simples -/

@[expose] public section
noncomputable section
namespace CatLib.SelfDualSphericalization

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CatLib
open CatLib.FusionCenter
open CatLib.SphericalCover (fourthSquare diagramEquivalence signedSimpleEquiv signedRepIso
  uniform involution ofInvolution_involution isoMk hom_iff signScalar uniform_involution exists_uniform_iso)
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] (sd : SelfDualSimples C)

attribute [local instance] Abelian.hasFiniteBiproducts monoidal coverRigid abelian forgetMonoidal

theorem coverMonoidalPreadditive : MonoidalPreadditive (Cover sd) :=
  monoidalPreadditive_of_faithful (SphericalCover.forget (fourthSquare (comparison sd)))

attribute [local instance] coverMonoidalPreadditive

/-- An equivariant extension problem splits into its positive and negative parts. -/
theorem coverInjective (A : Cover sd) : Injective A := by
  let E := diagramEquivalence (comparison sd)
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
theorem forgetExact : PreservesFiniteLimits (SphericalCover.forget (fourthSquare (comparison sd))) ∧
    PreservesFiniteColimits (SphericalCover.forget (fourthSquare (comparison sd))) := by
  let F := SphericalCover.forget (fourthSquare (comparison sd))
  apply ((Functor.exact_tfae F).out 1 4).mp
  intro S hs
  let := coverInjective sd S.X₁
  exact (hs.splittingOfInjective.map F).shortExact

/-- A self-dual fusion category has a fusion category of normalized lifts. -/
theorem coverFusion : IsFusionCategory ℂ (Cover sd) := by
  let F := SphericalCover.forget (fourthSquare (comparison sd))
  let : PreservesFiniteLimits F := (forgetExact sd).1
  let : PreservesFiniteColimits F := (forgetExact sd).2
  let : LocallyFinite ℂ (Cover sd) := {
    finite_length := finiteLength_of_faithful_exact ℂ F
    hom_finite X Y := inferInstanceAs (FiniteDimensional ℂ (X ⟶ Y)) }
  let : MonoidalLinear ℂ (Cover sd) := MonoidalLinear.ofFaithful ℂ F
  let : IsMultitensorCategory ℂ (Cover sd) := {}
  let : Abelian (SphericalCover (fourthSquare (comparison sd))) := abelian sd
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let : Finite (SimpleClass (Cover sd)) := Finite.of_equiv (Bool × SimpleClass C)
    (signedSimpleEquiv (comparison sd))
  apply IsFusionCategory.ofSemisimple ℂ _ (fun X =>
    semisimple_of_injectives (coverInjective sd) (LocallyFinite.finite_length (k := ℂ) X))
  let U := 𝟙_ (Cover sd)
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

/-- The fusion category on signed lifts uses the tensor product, direct sums
and dual objects constructed for the spherical cover. -/
abbrev coverFusionCategory : FusionCategory ℂ (Cover sd) :=
  FusionCategory.ofExisting ℂ (Cover sd)

/- Open this scope to work on the cover with the chosen fusion category and
its original abelian and monoidal structures, including in diagrams where
the ambient abelian structure is fixed explicitly. -/
namespace Cover
attribute [scoped instance] monoidal abelian coverRigid coverMonoidalPreadditive coverFusion coverFusionCategory
end Cover


/-- A self-duality downstairs intertwines each of its two uniform signed lifts
with the corresponding dual in the cover. -/
def uniformSelfDual (b : Bool) {X : C} (e : X ≅ Xᘁ) :
    uniform (comparison sd) b X ≅ rightDual sd (uniform (comparison sd) b X) := by
  let j := comparison sd
  let U := uniform j b X
  apply isoMk (X := U) (Y := rightDual sd U) e
  apply (hom_iff j (X := U) (Y := rightDual sd U) e.hom).mpr
  have eq : involution j (rightDual sd U) = rightAdjointMate (involution j U) :=
    ofInvolution_involution ..
  rw [eq, show involution j U = _ from uniform_involution j b X]
  have hm : rightAdjointMate (signScalar b • 𝟙 X) = signScalar b • rightAdjointMate (𝟙 X) := by
    simp [rightAdjointMate]
  rw [hm, rightAdjointMate_id, Linear.comp_smul, Linear.smul_comp]
  change signScalar b • (e.hom ≫ 𝟙 (Xᘁ : C)) = signScalar b • (𝟙 X ≫ e.hom)
  simp

/-- All simple lifts, and hence every object of the cover, are self-dual. -/
theorem cover_selfDual (A : Cover sd) : Nonempty (A ≅ Aᘁ) := by
  let j := comparison sd
  let : Abelian (SphericalCover (fourthSquare j)) := abelian sd
  have simpleCase (S : Cover sd) [Simple S] : Nonempty (S ≅ Sᘁ) := by
    obtain ⟨b, ⟨e⟩⟩ := exists_uniform_iso j S
    exact ⟨e ≪≫ uniformSelfDual sd b (objectSelfDual sd S.obj).some ≪≫ dualIso e⟩
  obtain ⟨n, V, hV, ⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := ℂ) A
  let (i : Fin n) : Simple (V i) := hV i
  exact ⟨e ≪≫ biproduct.mapIso (fun i => (simpleCase (V i)).some) ≪≫
    (rightDualBiproductIso V).symm ≪≫ dualIso e⟩

/-- The normalized lifts form a spherical fusion category with their
tautological pivotal structure. -/
theorem coverPivotal_spherical : (coverPivotal sd).IsSpherical :=
  fun A => pivotalDimension_iso _ (cover_selfDual sd A).some

/-- The pivotal dimension upstairs is the scalar quantum dimension
of the chosen lift downstairs. -/
theorem coverPivotal_dimension (A : Cover sd) :
    pivotalDimension ℂ (coverPivotal sd) A = quantumDimension ℂ A.lift.1.hom := by
  let e := TensorCategory.unitEndEquiv (C := C) (k := ℂ)
  let E := TensorCategory.unitEndEquiv (C := Cover sd) (k := ℂ)
  have val (z : ℂ) : (E z).asHom.1 = (e z).asHom := rfl
  change E.symm ((coverPivotal sd).dim A) = e.symm (leftQuantumTrace A.lift.1.hom)
  apply e.injective
  rw [AlgEquiv.apply_symm_apply]
  apply End.ext
  rw [← val, AlgEquiv.apply_symm_apply]
  exact coverPivotal_dim_val sd A

end CatLib.SelfDualSphericalization
