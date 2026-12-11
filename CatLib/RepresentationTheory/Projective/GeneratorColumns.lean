module

public import CatLib.RepresentationTheory.Projective.Action
public import CatLib.RepresentationTheory.Projective.Generator
public import CatLib.TensorCategory.Module.ExactActionProjectives
public import CatLib.TensorCategory.Module.RelativeDeligneDominance
public import CatLib.CategoryTheory.Abelian.FiniteWattsEvaluation
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import CatLib.Models.FiniteVectorSpaces

/-! # Invertibility of the column comparison for a Hom functor

For EGNO 7.12.20, the columns of the equivariant structure on `U`
define `V ⊗ Hom(U,X) → Hom(U,V ⊙ X)`. At `X = U` covariance gives
surjectivity and the column splitting bounds the dimension of the target.
A presentation by finite sums of `U` extends invertibility to every `X`.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveRep

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped TensorProduct MonoidalLeftAction ModuleCat
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

universe u v w
variable {k : Type u} [Field k] {G : Type v} [Group G] {H : Subgroup G}
    {M : Type w} [Category.{u} M] [Abelian M] [Linear k M] [MonoidalLeftAction (FDRep k G) M]
    [LinearModuleCategory (FDRep k G) M k] {U : M}
    (t : Module.Basis H k (U ⟶ U))
    (c : ∀ V : FDRep k G, V →ₗ[k] (U ⟶ V ⊙ₗ U))

/-- The tensor comparison induced by the columns of the structure on `U`. -/
def columnMap (V : FDRep k G) (X : M) : V ⊗[k] (U ⟶ X) →ₗ[k] (U ⟶ V ⊙ₗ X) :=
  TensorProduct.lift {
    toFun v := (Linear.leftComp k _ (c V v)).comp ((actionLeft M V).mapLinearMap k)
    map_add' := by
      intro v w
      ext f
      simp [Preadditive.add_comp]
    map_smul' := by
      intro r v
      ext f
      simp }

@[simp] theorem columnMap_tmul (V : FDRep k G) (X : M) (v : V) (f : U ⟶ X) :
    columnMap c V X (v ⊗ₜ[k] f) = c V v ≫ V ⊴ₗ f := rfl

variable (covariance : ∀ (g : H) (V : FDRep k G) (v : V),
    t g ≫ c V v = c V (V.ρ g.val v) ≫ V ⊴ₗ t g)

include covariance in
/-- Covariance puts every precomposition of a column in the image of the comparison. -/
theorem columnMap_mem_range (V : FDRep k G) (v : V) (a : U ⟶ U) :
    a ≫ c V v ∈ LinearMap.range (columnMap c V U) := by
  have h : LinearMap.range (Linear.rightComp k U (c V v)) ≤
      LinearMap.range (columnMap c V U) := by
    rw [← Submodule.map_top, ← t.span_eq, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨V.ρ g.val v ⊗ₜ[k] t g, (covariance g V v).symm⟩
  exact h ⟨a, rfl⟩

include covariance in
/-- A splitting of the columns suffices to prove bijectivity at `U`. -/
theorem columnMap_bijective (V : FDRep k G) (r : Fin (Module.finrank k V) → (V ⊙ₗ U ⟶ U))
    (coord : ∀ (v : V) i, c V v ≫ r i = (Module.finBasis k V).coord i v • 𝟙 U)
    (total : ∑ i, r i ≫ c V (Module.finBasis k V i) = 𝟙 _) :
    Function.Bijective (columnMap c V U) := by
  let b := Module.finBasis k V
  have surj : Function.Surjective (columnMap c V U) := by
    intro f
    change f ∈ LinearMap.range _
    rw [← Category.comp_id f, ← total]
    rw [Preadditive.comp_sum]
    apply Submodule.sum_mem
    intro i _
    rw [← Category.assoc]
    exact columnMap_mem_range t c covariance V _ _
  let q : (U ⟶ V ⊙ₗ U) →ₗ[k] (Fin (Module.finrank k V) → (U ⟶ U)) :=
    LinearMap.pi fun i => Linear.rightComp k U (r i)
  have surjq : Function.Surjective q := by
    intro f
    refine ⟨∑ i, f i ≫ c V (b i), ?_⟩
    funext j
    change (∑ i, f i ≫ c V (b i)) ≫ r j = f j
    rw [Preadditive.sum_comp]
    simp [Category.assoc, coord, b, Module.Basis.coord_apply, Linear.comp_smul]
  have le : Module.finrank k (V ⊗[k] (U ⟶ U)) ≤ Module.finrank k (U ⟶ V ⊙ₗ U) := by
    simpa only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Module.finrank_tensorProduct] using
      LinearMap.finrank_le_finrank_of_surjective surjq
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm le (LinearMap.finrank_le_finrank_of_surjective surj))).mpr surj, surj⟩

/-- A comparison of right-exact additive functors is invertible as soon
as it is invertible at a projective generator. -/
theorem isIso_of_generator {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    {F G : A ⥤ B} [F.Additive] [G.Additive] [PreservesFiniteColimits F]
    [PreservesFiniteColimits G] {P : A} [Projective P] (gen : GeneratesByFiniteSums P)
    (s : F ⟶ G) [IsIso (s.app P)] : IsIso s := by
  have comm (a : P ⟶ P) : G.map a ≫ inv (s.app P) = inv (s.app P) ≫ F.map a := by
    apply (cancel_mono (s.app P)).mp
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, s.naturality,
      IsIso.inv_hom_id_assoc]
  obtain ⟨r, hr, _⟩ := TensorPresentation.existsUnique_natTrans P gen (inv (s.app P)) comm
  refine ⟨r, TensorPresentation.natTrans_ext P gen ?_, TensorPresentation.natTrans_ext P gen ?_⟩
  · simp [hr]
  · simp [hr]

/-- The column map is natural in the module-category argument. -/
def columnComparison (V : FDRep k G) :
    (linearCoyoneda k M).obj (Opposite.op U) ⋙ tensorLeft V.V.obj ⟶
      actionLeft M V ⋙ (linearCoyoneda k M).obj (Opposite.op U) where
  app X := ModuleCat.ofHom (columnMap c V X)
  naturality {X Y} f := by
    apply ModuleCat.hom_ext
    refine TensorProduct.ext' fun v x => ?_
    change c V v ≫ V ⊴ₗ (x ≫ f) = (c V v ≫ V ⊴ₗ x) ≫ V ⊴ₗ f
    rw [Category.assoc, actionHomRight_comp]

include covariance in
/-- Invertibility of every component follows from the component at the generator. -/
theorem columnComparison_isIso [Projective U]
    (split : ∀ V : FDRep k G, ∃ r : Fin (Module.finrank k V) → (V ⊙ₗ U ⟶ U),
      (∀ (v : V) i, c V v ≫ r i = (Module.finBasis k V).coord i v • 𝟙 U) ∧
      ∑ i, r i ≫ c V (Module.finBasis k V i) = 𝟙 _)
    (sep : IsSeparator U) (V : FDRep k G) : IsIso (columnComparison c V) := by
  let : RigidCategory (FDRep k G) := BraidedCategory.rigidCategoryOfRightRigidCategory
  let := (actionLeft_exact (M := M) V).2
  let := linearCoyoneda_preservesFiniteColimits_of_projective k U
  have gen : GeneratesByFiniteSums U := fun X =>
    ⟨_, _, FiniteRightAdjoint.epi_basisDesc k U X sep⟩
  obtain ⟨r, coord, total⟩ := split V
  let e := LinearEquiv.ofBijective _ (columnMap_bijective t c covariance V r coord total)
  let : IsIso ((columnComparison c V).app U) := inferInstanceAs (IsIso e.toModuleIso.hom)
  exact isIso_of_generator gen _

end CatLib.ProjectiveRep
