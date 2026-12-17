/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:27:49 +08:00
-/
module

public import CatLib.TensorCategory.Module.DualIndecomposable
public import CatLib.TensorCategory.Module.BlockMoritaIdeals
public import CatLib.TensorCategory.Module.PrecompositionExact

/-! # Indecomposability of the dual as a multitensor category

For two nonzero module endofunctors P and Q, some rank-one functor
between them gives a nonzero composite. Therefore a two-sided direct
decomposition cannot have two nonzero ideals, even when the original
module category is decomposable.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

universe u v w
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteTensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k] (exactM : IsExactModuleAction C M)

local notation "D" => DualModuleCategory C M k
local notation "R" => (DualModuleCategory C M k)ᴹᵒᵖ

omit [FiniteAbelianCategory k M] in
/-- A nonzero module endofunctor is nonzero on at least one object. -/
theorem exists_nonzero_value (F : R) (nz : ¬ IsZero F) :
    ∃ m : M, ¬ IsZero (F.unmop ⊙ₗ m) := by
  by_contra! all
  apply nz
  apply (IsZero.iff_id_eq_zero _).mpr
  apply Quiver.Hom.unmop_inj
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext m
  exact (all m).eq_of_src _ _

include exactM in
/-- In the tensor order of the reversed dual, a suitable intermediate
object connects any two given nonzero objects. -/
theorem exists_nonzero_composite (P Q : R) (p : ¬ IsZero P) (q : ¬ IsZero Q) :
    ∃ T : R, ¬ IsZero ((P ⊗ T) ⊗ Q) := by
  let := finiteMultitensorOfExact k exactM
  let := linearModuleCategory k exactM
  let : Simple (𝟙_ C) := RingCategory.simpleUnit k
  obtain ⟨x,hx⟩ := exists_nonzero_value k P p
  obtain ⟨y,hy⟩ := exists_nonzero_value k Q q
  obtain ⟨F,f,hf⟩ := exists_translate_epi_of_nonzero (C := C) k (P.unmop ⊙ₗ x) y hx
  refine ⟨mop F, fun z => hy ?_⟩
  let H := Q.unmop.unmop.obj.toFunctor
  let : PreservesFiniteColimits H := Q.unmop.unmop.property.1
  apply IsZero.of_epi (H.map f)
  exact (actionRight D x).map_isZero ((unmopFunctor D).map_isZero z)

/-- A reversed dual of a finite exact module category over a finite tensor
category is indecomposable. No semisimplicity or field closure is needed. -/
theorem reverse_indecomposable :
    letI := reverseFiniteMultitensorOfExact k exactM
    IsIndecomposableMultitensorCategory R := by
  let := reverseFiniteMultitensorOfExact k exactM
  intro S T hs ht disj _
  by_cases zero : ∀ P, S P → IsZero P
  · exact Or.inl zero
  push Not at zero
  obtain ⟨P,p,np⟩ := zero
  right
  intro Q q
  by_contra nq
  obtain ⟨Z,nz⟩ := exists_nonzero_composite k exactM P Q np nq
  exact nz (disj _ (hs.tensor_right _ _ (hs.tensor_right _ _ p)) (ht.tensor_left _ _ q))

end CatLib.DualModuleCategory
