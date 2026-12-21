/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 11:31:52 +08:00
-/
module

public import CatLib.TensorCategory.Module.TranslationTensor
public import CatLib.TensorCategory.Center.ExactCenterCriterion
public import CatLib.TensorCategory.InjectiveDimension

/-! # Dimensions and essential surjectivity of right translation -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open DualModuleCategory
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] FiniteTensorCategory.reverseTensor monoidalOppositeLeftAction
attribute [local instance] endofunctorMonoidalCategory
set_option maxHeartbeats 1400000
set_option maxRecDepth 4700
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type*} [Field k] {C D M N : Type u}
    [Category.{v} C] [Category.{v} D] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction D N] [MonoidalRightAction C N]
    [LinearModuleCategory C M k] [LinearModuleCategory Dᴹᵒᵖ M k]
    [LinearModuleCategory D N k] [LinearModuleCategory Cᴹᵒᵖ N k]
    [b : BimoduleCategory C D M] [d : BimoduleCategory D C N]
    (p : InverseBimoduleCategories.{v,u} k C D M N)

namespace InverseBimoduleCategories
open FiniteTensorCategory
local notation "L" => b.dualTranslations k

/-- Interchange the two inverse pairings. -/
def reversePair : InverseBimoduleCategories.{v,u} k D C N M := ⟨p.right,p.left⟩

include p

/-- The unit in the dual has scalar endomorphisms by full faithfulness. -/
def endIdentity : k ≃ₐ[k] End (ModuleFunctor.id C M) := by
  let F := L
  let hF := p.fullyFaithful_dualTranslations
  let a : End (𝟙_ Dᴹᵒᵖ) ≃ₐ[k] End (F.obj (𝟙_ Dᴹᵒᵖ)) := {
    __ := hF.mulEquivEnd (𝟙_ Dᴹᵒᵖ)
    map_add' f g := End.ext (F.map_add (f := f.asHom) (g := g.asHom))
    commutes' r := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      apply End.ext
      change F.map (r • 𝟙 (𝟙_ Dᴹᵒᵖ)) = r • 𝟙 (F.obj (𝟙_ Dᴹᵒᵖ))
      rw [F.map_smul, F.map_id] }
  exact (((TensorCategory.unitEndEquiv (k := k) (C := Dᴹᵒᵖ)).trans a).trans
    (endAlgEquivOfIso k (Functor.Monoidal.εIso F).symm)).trans (DualModuleCategory.unitEndForget k)

omit [LinearModuleCategory C M k] [LinearModuleCategory D N k] [LinearModuleCategory Cᴹᵒᵖ N k] in
theorem simple_exists : Nonempty (SimpleClass M) := by
  obtain ⟨m,n,h⟩ := p.nonzero_pair
  let F := p.left.tensor.obj.first n
  let : F.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (p.left.tensor.property.1 n).1
  obtain ⟨i,_,_⟩ := (LocallyFinite.finite_length (k := k) m).exists_epi_simple
    (fun z => h (F.map_isZero z))
  exact ⟨i⟩

omit [LinearModuleCategory D N k] [LinearModuleCategory Cᴹᵒᵖ N k] in
theorem single_orbit (ex : IsExactModuleAction C M) :
    IsIndecomposableModuleCategory k C M := by
  classical
  let S := p.endIdentity.symm.toAlgHom.comp (ModuleFunctor.orbitScalars k ex)
  have inj : Function.Injective S :=
    p.endIdentity.symm.injective.comp (ModuleFunctor.orbitScalars_injective k ex)
  have eq (i j : ActionOrbit k ex) : i = j := by
    let f : ActionOrbit k ex → k := fun o => if o = i then 1 else 0
    have hf : algebraMap k (ActionOrbit k ex → k) (S f) = f := inj (S.commutes (S f))
    have hij : f i = f j := (congrFun hf.symm i).trans (congrFun hf j)
    by_contra ne
    simp [f, Ne.symm ne] at hij
  apply indecomposable_of_translate_hom
  intro X Y hx hy
  obtain ⟨i, _, _⟩ := (LocallyFinite.finite_length (k := k) X).exists_epi_simple hx
  let o := Quotient.mk (actionOrbitSetoid k ex) i
  have all (Z : M) : actionComponent k ex o Z := fun _ _ => eq _ _
  exact actionComponent.translate_hom k ex o (all X) (all Y) hx hy

variable [IsAlgClosed k]

omit [LinearModuleCategory D N k] [LinearModuleCategory Cᴹᵒᵖ N k] in
/-- The right translation embedding has target of dimension FPdim C. -/
theorem translation_dimension (ex : IsExactModuleAction C M) :
    globalFPDim k D ≤ globalFPDim k C ∧
      (globalFPDim k D = globalFPDim k C ↔ (L).IsEquivalence) := by
  let := p.simple_exists
  have irr := p.single_orbit ex
  let := irr.finiteAbelian_of_exact k ex
  let := finiteTensorOfIndecomposable k ex irr
  let := p.fullyFaithful_dualTranslations.full
  let : IsTensorFunctor k (L) := p.tensor_dualTranslations ex
  have h := IsTensorFunctor.injectiveDimension k (L)
  rw [globalFPDim_reverse,← globalFPDim_of_exact k ex irr] at h
  exact h

theorem translation_equivalence (ex : IsExactModuleAction C M) (ey : IsExactModuleAction D N) :
    (L).IsEquivalence :=
  (p.translation_dimension ex).2.mp (le_antisymm (p.translation_dimension ex).1
    (p.reversePair.translation_dimension ey).1)

end InverseBimoduleCategories
end CatLib
