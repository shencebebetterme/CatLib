/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:03:31 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SubquotientImageFinite
public import CatLib.CategoryTheory.Abelian.MatrixCoefficientCoend
public import CatLib.TensorCategory.ImageFactorization

/-!
# Full tensor subcategories of finite tensor categories

The closure conditions of EGNO 4.11.1 do not require closure under
extensions. To see finiteness, take the largest quotient of a projective
generator that lies in the subcategory. It is still a separator, and the
same universal quotients give enough projectives. The inclusion uses the
ambient tensor product, dualities and scalar multiplication.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory Limits
open scoped ZeroObject
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

/-- A full subcategory closed under subquotients and finite direct sums
inherits finiteness, even if it is not closed under extensions. -/
theorem FiniteAbelianCategory.ofClosedUnderSubquotients (k : Type*) [Field k]
    {D : Type*} [Category* D] [Abelian D] [Linear k D] [FiniteAbelianCategory k D]
    (P : ObjectProperty D) [P.ContainsZero] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] [P.IsClosedUnderFiniteProducts] :
    FiniteAbelianCategory k P.FullSubcategory := by
  have : PreservesFiniteLimits P.ι := by
    have := P.preservesKernels_ι
    exact Functor.preservesFiniteLimits_of_preservesKernels _
  have : PreservesFiniteColimits P.ι := by
    have := P.preservesCokernels_ι
    exact Functor.preservesFiniteColimits_of_preservesCokernels _
  let := LocallyFinite.of_faithful_exact k P.ι
  let finite := LocallyFinite.finite_length (C := D) (k := k)
  obtain ⟨G, _, sep⟩ := FiniteAbelianCategory.exists_projective_separator (C := D) k
  let Z : P.FullSubcategory := ⟨0, P.prop_zero⟩
  obtain ⟨Q, q, _, lift⟩ := exists_universal_quotient P finite (Y := Z) (0 : G ⟶ 0)
  have hQ : IsSeparator Q := by
    apply (Preadditive.isSeparator_iff Q).2
    intro X Y f kill
    apply P.ι.map_injective
    rw [Functor.map_zero]
    apply (Preadditive.isSeparator_iff G).1 sep
    intro a
    obtain ⟨b, rfl⟩ := lift X a
    rw [Category.assoc]
    have hb : b ≫ P.ι.map f = 0 := by
      exact congrArg (fun t : Q ⟶ Y => t.hom) (kill (P.homMk b))
    rw [hb, comp_zero]
  have := (LocallyFinite.finite_length (k := k) Q).finite_simples_of_separator hQ
  have := enoughProjectives_of_closedUnderSubobjects P finite
  obtain ⟨A, proj, gen⟩ := LocallyFinite.exists_projective_separator (C := P.FullSubcategory) k
  exact ofProjectiveSeparator k A gen

namespace IsTensorSubcategory
section Closure
variable {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D]
    [RigidCategory D] {P : ObjectProperty D}
    (h : IsTensorSubcategory P)

include h

theorem isMonoidal : P.IsMonoidal where
  prop_unit := h.unit
  prop_tensor _ _ := h.tensor

theorem closedUnderSubobjects : P.IsClosedUnderSubobjects where
  prop_of_mono f _ := h.subquotient ⟨_, f, 𝟙 _, inferInstance, inferInstance⟩

theorem closedUnderQuotients : P.IsClosedUnderQuotients where
  prop_of_epi f _ := h.subquotient ⟨_, 𝟙 _, f, inferInstance, inferInstance⟩

theorem containsZero : P.ContainsZero := by
  have := h.closedUnderSubobjects
  exact ⟨0, isZero_zero _, P.prop_of_mono (0 : (0 : D) ⟶ 𝟙_ D) h.unit⟩

theorem closedUnderFiniteProducts : P.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := by
    have := h.closedUnderSubobjects
    let := Fintype.ofFinite J
    apply ObjectProperty.IsClosedUnderLimitsOfShape.mk'
    rintro _ ⟨G, hG⟩
    let Y := G.obj ∘ Discrete.mk
    let e := Fintype.equivFin J
    let t : limit G ≅ ⨁ (Y ∘ e.symm) := HasLimit.isoOfNatIso Discrete.natIsoFunctor ≪≫
      (biproduct.isoProduct Y).symm ≪≫ biproduct.whiskerEquiv e (fun i => eqToIso (by simp))
    exact P.prop_of_mono t.hom (h.sum _ fun i => hG ⟨e.symm i⟩)

/-- The abelian structure uses the ambient kernels and cokernels. -/
@[instance_reducible] def abelian : Abelian P.FullSubcategory := by
  have := h.containsZero
  have := h.closedUnderSubobjects
  have := h.closedUnderQuotients
  have := h.closedUnderFiniteProducts
  infer_instance

theorem preservesFiniteLimits_ι : PreservesFiniteLimits P.ι := by
  let := h.abelian
  have := h.containsZero
  have := h.closedUnderSubobjects
  have := P.preservesKernels_ι
  exact Functor.preservesFiniteLimits_of_preservesKernels _

theorem preservesFiniteColimits_ι : PreservesFiniteColimits P.ι := by
  let := h.abelian
  have := h.containsZero
  have := h.closedUnderQuotients
  have := P.preservesCokernels_ι
  exact Functor.preservesFiniteColimits_of_preservesCokernels _

end Closure

section Finite
variable (k : Type*) [Field k] {D : Type*} [Category* D] [FiniteTensorCategory k D]
    {P : ObjectProperty D} (h : IsTensorSubcategory P)
include h

/-- A tensor subcategory of a finite tensor category is finite tensor. -/
@[instance_reducible] def finiteTensorCategory : FiniteTensorCategory k P.FullSubcategory := by
  have := h.containsZero
  have := h.closedUnderSubobjects
  have := h.closedUnderQuotients
  have := h.closedUnderFiniteProducts
  have := h.isMonoidal
  let := h.rigidCategory
  let := FiniteAbelianCategory.ofClosedUnderSubquotients k P
  let : IsMultitensorCategory k P.FullSubcategory := {}
  let : IsTensorCategory k P.FullSubcategory := {
    unit_scalars := (bijective_algebraMap_end_map_iff k P.ι P.fullyFaithfulι
      (𝟙_ P.FullSubcategory)).mp (IsTensorCategory.unit_scalars (k := k) (C := D)) }
  exact FiniteTensorCategory.ofExisting k _

/-- The full inclusion is an exact tensor functor, with its inherited tensorators. -/
theorem isTensorFunctor_inclusion :
    letI := h.isMonoidal
    letI := h.finiteTensorCategory k
    IsTensorFunctor k P.ι := by
  have := h.isMonoidal
  let := h.finiteTensorCategory k
  have := h.preservesFiniteLimits_ι
  have := h.preservesFiniteColimits_ι
  exact { exactSeq := fun _ hs => hs.map_of_exact _ }

end Finite
end IsTensorSubcategory
end CatLib
