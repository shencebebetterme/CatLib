/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 13:50:07 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.Criterion
public import CatLib.TensorCategory.RelativeSequence.BaseChange
public import CatLib.TensorCategory.Module.InternalHomDuality
public import CatLib.TensorCategory.Center.FactorizationOrder

/-! # Regular extensions from finite exact factorizations -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace FiniteFactorization

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {A C : Type*} {B : Type (u+1)}
    [Category.{u} A] [Category.{u} B] [Category.{u} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    {j : C ⥤ B} [j.Additive] [j.Monoidal] [IsTensorFunctor k j] [j.Full]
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

/-- The quotient variable comes first in the action presentation. -/
def Exact.product (h : Exact (k := k) i j) : DeligneTensorProduct.{u,u+1} k C A B :=
  h.matching.product.swap

theorem Exact.extends_action (h : Exact (k := k) i j) : Extends i h.product := by
  constructor
  · intro Y m
    exact ⟨(α_ _ _ _).symm ≪≫ tensorIso (Functor.Monoidal.μIso i Y m) (Iso.refl _)⟩
  intro Y
  exact ⟨tensorRight (j.obj Y),inferInstance,MultiringCategory.tensorRight_lex k _,
    (MultiringCategory.tensorRight_rex k _).1,fun X n => ⟨α_ X n _⟩,
    fun X m => ⟨α_ (i.obj m) _ _ ≪≫ tensorIso (Iso.refl _) (Functor.Monoidal.μIso j X Y)⟩⟩

@[instance_reducible] def Exact.sliceLinear (h : Exact (k := k) i j) :
    letI := RestrictAction.action i B
    (slice h.product).LeftLinear A := by
  letI := RestrictAction.action i B
  have e : slice h.product = actionRight A (j.obj (𝟙_ C)) := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro X Y f
    change i.map f ⊗ₘ j.map (𝟙 (𝟙_ C)) = 𝟙 _ ≫ (i.map f ▷ j.obj (𝟙_ C)) ≫ 𝟙 _
    simp
  rw [e]
  exact (actionRightModuleFunctor (C := A) (j.obj (𝟙_ C))).linear

theorem Exact.closed (h : Exact (k := k) i j) : Closed i h.product := by
  intro m _ n Y b
  have a := TensorFunctor.image_subcategory k i
  have mem (t : A) : i.essImage ((slice h.product).obj t) :=
    ⟨t,⟨(ρ_ _).symm ≪≫ tensorIso (Iso.refl _) (Functor.Monoidal.εIso j)⟩⟩
  obtain ⟨X,⟨e⟩⟩ := a.tensor (mem n) (a.dual (mem m)).2
  exact ⟨X,⟨e ≪≫ (ModuleInternalHom.regular _ _).uniqueUpToIso b⟩⟩

/-- The regular extension with first factor as kernel. -/
theorem Exact.regular_exact (h : Exact (k := k) i j) : IsExact i h.product := by
  let := RingCategory.simpleUnit (C := A) k
  have nz : ∃ m : A, ¬ IsZero m := ⟨𝟙_ A,Simple.not_isZero _⟩
  exact ⟨surjective i h.product h.sliceLinear (regular_transitive k)
    (regular_transitive k) nz,(h.extends_action.normal_iff nz).mpr h.closed⟩

end FiniteFactorization
end CatLib
