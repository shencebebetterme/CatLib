/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Laws
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Example 4.1.2: the fusion category of finite-dimensional vector spaces

The tensor product, braiding, linear maps, and right duals on `FGModuleCat k`
are supplied by Mathlib. Opening the scope
`CatLib.FiniteVectorSpaces` selects its braided
construction of the left dual from the right dual.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace CatLib.FiniteVectorSpaces

universe u

variable (k : Type u) [Field k]

private abbrev inclusion := forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)

/-- The one-dimensional vector space `k` is a simple object of `FGModuleCat k`. -/
theorem simple_line : Simple (FGModuleCat.of k k) := by
  have : Simple ((inclusion k).obj (FGModuleCat.of k k)) :=
    simple_iff_isSimpleModule.mpr (inferInstance : IsSimpleModule k k)
  exact (inclusion k).simple_of_simple_obj _

attribute [local instance] simple_line

/-- A vector space `V` whose elements are all zero is a zero object. -/
theorem isZero_of_subsingleton (V : FGModuleCat.{u} k) [Subsingleton V] : IsZero V := by
  apply (IsZero.iff_id_eq_zero _).2
  ext x
  exact Subsingleton.elim _ _

/-- A nonzero vector in a simple `V` gives a nonzero map from the simple line
`k`; Schur's lemma makes it an isomorphism. -/
theorem line_iso_simple (V : FGModuleCat.{u} k) [Simple V] : Nonempty (FGModuleCat.of k k ≅ V) := by
  have : Nontrivial V := not_subsingleton_iff_nontrivial.mp
    fun _ ↦ Simple.not_isZero V (isZero_of_subsingleton k V)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let f : FGModuleCat.of k k ⟶ V := FGModuleCat.ofHom (LinearMap.toSpanSingleton k V v)
  have hf : f ≠ 0 := by
    intro h
    apply hv
    have eq := congrArg (fun g : FGModuleCat.of k k ⟶ V ↦ g.hom.hom (1 : k)) h
    change (1 : k) • v = 0 at eq
    simpa using eq
  have := isIso_of_hom_simple hf
  exact ⟨asIso f⟩

/-- Up to isomorphism there is just one simple finite-dimensional vector space over `k`. -/
theorem simpleClass_eq_line (i : SimpleClass (FGModuleCat.{u} k)) : i = .of (FGModuleCat.of k k) := by
  rw [← SimpleClass.of_rep i, SimpleClass.of_eq_iff]
  exact (line_iso_simple k i.rep).map Iso.symm

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A basis identifies `V` with a biproduct of `finrank k V` copies of the line. -/
theorem semisimple (V : FGModuleCat.{u} k) : IsFiniteSemisimple V := by
  let Vᵢ : Fin (Module.finrank k V) → FGModuleCat.{u} k := fun _ ↦ FGModuleCat.of k k
  refine ⟨_, Vᵢ, fun _ ↦ simple_line k, ⟨(inclusion k).preimageIso ?_⟩⟩
  exact (Module.finBasis k V).equivFun.toModuleIso ≪≫
    (ModuleCat.biproductIsoPi ((inclusion k).obj ∘ Vᵢ)).symm ≪≫ ((inclusion k).mapBiproduct Vᵢ).symm

/-- The kernel sequence of a surjective functional `f` on `V` is short exact
in the category of finite-dimensional spaces, with simple quotient `k`. -/
def kernelSequence (V : FGModuleCat.{u} k) (f : V →ₗ[k] k) : ShortComplex (FGModuleCat.{u} k) where
  f := FGModuleCat.ofHom f.ker.subtype
  g := FGModuleCat.ofHom f
  zero := by ext x; exact x.property

/-- Exactness of the kernel sequence of `f` follows by forgetting to all `k`-modules. -/
theorem kernelSequence_shortExact (V : FGModuleCat.{u} k) (f : V →ₗ[k] k) (hf : Function.Surjective f) :
    (kernelSequence k V f).ShortExact := by
  have h : ((kernelSequence k V f).map (inclusion k)).ShortExact := f.shortExact_shortComplexKer hf
  exact ShortComplex.ShortExact.mk' (((kernelSequence k V f).exact_map_iff_of_faithful (inclusion k)).1 h.exact)
    ((inclusion k).mono_of_mono_map h.mono_f) ((inclusion k).epi_of_epi_map h.epi_g)

/-- Repeatedly take the kernel of a nonzero functional on `V`. Each kernel
has smaller dimension and each successive quotient is the line `k`. -/
theorem finite_length (V : FGModuleCat.{u} k) : HasFiniteLength V := by
  classical
  by_cases hV : Subsingleton V
  · exact ⟨.zero (isZero_of_subsingleton k V)⟩
  have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hV
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k hv
  have surj : Function.Surjective f := fun a ↦ ⟨a • v, by simp [hf]⟩
  have hlt : Module.finrank k f.ker < Module.finrank k V :=
    Submodule.finrank_lt (fun h ↦ by simp [LinearMap.ker_eq_top.mp h] at hf)
  obtain ⟨s⟩ := finite_length (FGModuleCat.of k f.ker)
  exact ⟨.snoc (kernelSequence k V f) (kernelSequence_shortExact k V f surj) (simple_line k) s⟩
termination_by Module.finrank k V

/-- Finite-dimensional vector spaces are projective, by the lifting property
for a free module and fullness of the inclusion in all `k`-modules. -/
theorem projective (V : FGModuleCat.{u} k) : Projective V :=
  (inclusion k).projective_of_map_projective (ModuleCat.projective_of_free (Module.finBasis k V))

/-- Every endomorphism of the line is multiplication by its value at one. -/
theorem unit_scalars : Function.Bijective (algebraMap k (End (𝟙_ (FGModuleCat.{u} k)))) := by
  change Function.Bijective (algebraMap k (End (FGModuleCat.of k k)))
  refine ⟨(algebraMap k _).injective, fun f ↦ ?_⟩
  refine ⟨f.asHom.hom.hom (1 : k), End.ext ?_⟩
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change f.asHom.hom.hom 1 * x = f.asHom.hom.hom x
  simpa [mul_comm] using (f.asHom.hom.hom.map_smul x (1 : k)).symm

/-- Use the braiding to supply left duals of finite-dimensional spaces from
Mathlib's right duals. Activate this choice with the `FiniteVectorSpaces` scope. -/
scoped instance rigid : RigidCategory (FGModuleCat.{u} k) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

/-- The finite abelian category of finite-dimensional spaces over `k`. -/
instance finiteAbelian : FiniteAbelianCategory k (FGModuleCat.{u} k) where
  hom_finite _ _ := inferInstance
  finite_length := finite_length k
  presentation V := ⟨{ p := V, projective := projective k V, f := 𝟙 V }⟩
  exists_cover V _ := ⟨V, 𝟙 V, projective k V, inferInstance, fun q _ epi ↦ ⟨q, epi, by simp⟩⟩
  finite_simples := by
    have : Subsingleton (SimpleClass (FGModuleCat.{u} k)) :=
      ⟨fun i j ↦ (simpleClass_eq_line k i).trans (simpleClass_eq_line k j).symm⟩
    infer_instance

/-- Example 4.1.2. For any field `k`, finite-dimensional vector spaces over
`k` with their usual tensor product form a fusion category. -/
instance fusion [RigidCategory (FGModuleCat.{u} k)] : IsFusionCategory k (FGModuleCat.{u} k) where
  semisimple := semisimple k
  unit_scalars := unit_scalars k

end CatLib.FiniteVectorSpaces
