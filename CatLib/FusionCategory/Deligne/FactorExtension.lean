/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 12:43:06 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.FactorProduct
public import CatLib.TensorCategory.RelativeSequence.BaseChange
public import CatLib.TensorCategory.Module.InternalHomDuality

/-! # The regular extension associated with an exact factorization -/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
namespace CatLib.ClosedSimpleClasses.ExactFactorization
open DeligneTensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory fusionProductCategory
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)} [CategoryTheory.Category.{u} C]
    [FusionCategory k C] [Fintype (SimpleClass C)] {S T : ClosedSimpleClasses k C}
open RelativeSequence MonoidalLeftAction
open scoped MonoidalLeftAction
attribute [local instance] regularLinearModuleCategory

theorem regular_transitive (k : Type*) [Field k] {D : Type*} [Category* D] [FiniteTensorCategory k D] :
    TransitiveAction D D := by
  intro m hm n
  let := RingCategory.simpleUnit (C := D) k
  let := (coevaluation_mono_evaluation_epi m (mᘁ)
    (fun h => hm ((IsZero.iff_id_eq_zero m).2 h))).2
  have : Epi (n ◁ ε_ m (mᘁ)) := (tensorLeft n).map_epi _
  exact ⟨n ⊗ (mᘁ : D),_,𝟙 _,(α_ n (mᘁ : D) m).hom ≫ n ◁ ε_ m (mᘁ) ≫ (ρ_ n).hom,
    inferInstance,by infer_instance⟩

variable (h : S.ExactFactorization T)

theorem extends_action : Extends S.property.ι h.product := by
  constructor
  · intro Y m
    exact ⟨(α_ Y.obj m.obj (𝟙_ C)).symm⟩
  intro Y
  let (X : C) : Projective X := FusionCategory.projective k X
  have ex := exact_of_all_projective (tensorRight Y.obj)
  exact ⟨tensorRight Y.obj,inferInstance,ex.1,ex.2,
    fun X n => ⟨α_ X n Y.obj⟩,fun X m => ⟨α_ m.obj X.obj Y.obj⟩⟩

@[instance_reducible] def sliceLinear :
    letI := RestrictAction.action S.property.ι C
    (slice h.product).LeftLinear S.Category := by
  letI := RestrictAction.action S.property.ι C
  have e : slice h.product = actionRight S.Category (𝟙_ C) := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro X Y f
    change f.hom ⊗ₘ (𝟙 (𝟙_ C)) = 𝟙 _ ≫ f.hom ▷ (𝟙_ C) ≫ 𝟙 _
    simp
  rw [e]
  exact (actionRightModuleFunctor (C := S.Category) (𝟙_ C)).linear

theorem closed : Closed S.property.ι h.product := by
  intro m _ n Y b
  let X := (slice h.product).obj n ⊗ (((slice h.product).obj m)ᘁ : C)
  have mem (t : S.Category) : S.property ((slice h.product).obj t) :=
    ObjectProperty.prop_tensor t.property (ObjectProperty.prop_unit S.property)
  have p : S.property X := ObjectProperty.prop_tensor (mem n) (S.rightDual_mem (mem m))
  exact ⟨⟨X,p⟩,⟨(ModuleInternalHom.regular _ _).uniqueUpToIso b⟩⟩

theorem inclusion (S : ClosedSimpleClasses k C) : IsTensorFunctor k S.property.ι := by
  let (X : S.Category) : Projective X := FusionCategory.projective k X
  let ⟨_,_⟩ := exact_of_all_projective S.property.ι
  exact { exactSeq := fun _ t => t.map_of_exact S.property.ι }

attribute [local instance] inclusion

/-- Gelaki, Theorem 4.1(ii), the regular extension with kernel S and quotient T. -/
theorem regular_exact : IsExact S.property.ι h.product := by
  let := FusionCategory.simpleUnit (C := S.Category) k
  have nz : ∃ m : S.Category, ¬ IsZero m := ⟨𝟙_ S.Category,Simple.not_isZero _⟩
  exact ⟨surjective S.property.ι h.product h.sliceLinear (regular_transitive k)
    (regular_transitive k) nz,(h.extends_action.normal_iff nz).mpr h.closed⟩

end CatLib.ClosedSimpleClasses.ExactFactorization
