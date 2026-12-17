/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:35:25 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildDifferentialComparison
public import CatLib.TensorCategory.Module.HochschildTensorComplex

/-! # The chain isomorphism of EGNO Proposition 7.22.7 -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite ModuleInternalHom Functor.Monoidal MonObj Words
open scoped CategoryTheory.Prod MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteMultitensorCategory.reverseTensor
universe u v l
variable (k : Type l) [Field k] {C : Type u} {E : Type*} [Category.{v} C] [Category.{v} E]
  [FiniteMultitensorCategory k C] [Abelian E] [Linear k E] [MonoidalCategory E] [RigidCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]
  [MonoidalLeftAction E C] [(actionRight E (𝟙_ C)).Additive] [(actionRight E (𝟙_ C)).Linear k]
  {A : E} (h : ModuleInternalHom E (𝟙_ C) (𝟙_ C) A)
  (T : DeligneTensorProduct.{v,max (v+1) l} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
  (r : RegularEnvelopingAction T.tensor.obj)
local notation "V" => Equivalence.functor (dualKernel (unmopEquiv C))
local notation "H" => algebraKernel k h T (unmopEquiv C) r.orbit
local notation "J" => T.tensor.obj
local notation "Word" => DavydovYetter.Multilinear.Word

local notation "δ" => differential (endAlgebra h) k (Bimod.regular (endAlgebra h))
local notation "D" => degreeEquiv k h T r.orbit
local notation "I" => tensorFunctorEquiv k h T r.orbit

include h T r in
/-- The categorical face relations follow from the coend comparison in every degree. -/
theorem tensorBoundaryLaws : TensorBoundaryLaws k C := by
  have comm (n : ℕ) (x : tensorCochains (C := C) k n) :
      tensorBoundary n x.val = ((D) (n+1) ((δ) n (((D) n).symm x))).val := by
    have e : ((D) (n+1) ((δ) n (((D) n).symm x))).val = tensorBoundary n (((D) n (((D) n).symm x))).val :=
      wordComponents_differential k h T r n _
    rw [LinearEquiv.apply_symm_apply] at e
    exact e.symm
  refine ⟨fun n x => ?_,fun n x y => ?_,fun n a x => ?_,fun n x => ?_⟩
  · rw [comm]
    intro _ _ q
    exact (((D) (n+1) ((δ) n (((D) n).symm x))).property) q
  · rw [comm,comm,comm,map_add,map_add,map_add]
    rfl
  · rw [comm,comm,map_smul,map_smul,map_smul]
    rfl
  · rw [comm,comm,LinearEquiv.symm_apply_apply,differential_sq,map_zero]
    rfl

local notation "L" => tensorBoundaryLaws k h T r

/-- Degreewise comparison with the original (not dual-labelled) tensor functor. -/
theorem tensorFunctorEquiv_differential (n : ℕ) (f : power (endAlgebra h) n ⟶ A) :
    (I) (n+1) ((δ) n f) = tensorDifferential k C (L) n ((I) n f) := by
  have coord (i : ℕ) (q : power (endAlgebra h) i ⟶ A) :
      tensorCoordinates k C i ((I) i q) = (D) i q := by
    simp only [tensorCoordinates,tensorFunctorEquiv,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply]
  apply (tensorCoordinates k C (n+1)).injective
  apply Subtype.ext
  rw [tensorDifferential_apply,coord,coord]
  exact wordComponents_differential k h T r n f

/-- The actual chain isomorphism. The universe lift allows the object universe of C
to exceed the universe of its morphism spaces. -/
def tensorComparisonIso :
    ((ModuleCat.uliftFunctor.{u,v} k).mapHomologicalComplex _).obj
      (complex (endAlgebra h) k (Bimod.regular (endAlgebra h))) ≅ tensorComplex k C (L) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => ModuleTransport.component.{u,v} ((I) n)) (by
    intro i j hij
    change i + 1 = j at hij
    subst j
    simp only [Functor.mapHomologicalComplex_obj_d,complex,tensorComplex,CochainComplex.of,CochainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    exact (tensorFunctorEquiv_differential k h T r i f.down).symm)

/-- The induced linear equivalence on cohomology. -/
def tensorCohomologyEquiv (n : ℕ) :
    (complex (endAlgebra h) k (Bimod.regular (endAlgebra h))).homology n ≃ₗ[k] (tensorComplex k C (L)).homology n :=
  (ModuleTransport.liftHomologyEquiv.{u,v} _ n).trans (HomologicalComplex.homologyMapIso (tensorComparisonIso k h T r) n).toLinearEquiv

end CatLib.InternalHochschild
