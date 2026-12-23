/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 14:48:53 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.RightCoordinates

/-! # Characters as endomorphisms of the induced algebra -/

@[expose] public section
noncomputable section
namespace CatLib.TensorExactSequence
open CategoryTheory Limits MonoidalCategory Category TensorFunctor
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
universe u
variable (k : Type u) [Field k] {B : Type (u+1)} {C D : Type*}
    [Category.{u} B] [Category* C] [Category* D]
    [FiniteTensorCategory k B] [TensorCategory k C] [TensorCategory k D]
    {i : B ⥤ C} {F : C ⥤ D} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F] (s : TensorExactSequence i F)
    {L R : D ⥤ C} (a : L ⊣ F) (b : F ⊣ R)
local notation "U" => 𝟙_ D
local notation "A" => Mon.X (inducedUnitAlgebra b)
local notation "e" => b.counit.app (U)
local notation "J" => i ⋙ F


open IsSumOfTensorUnits
local notation "B₀" => inducedUnitAlgebra b
local notation "V" => s.rightCoordinates k a b

/-- Endomorphisms of the underlying object identify with linear functionals
on the induced Hopf algebra. -/
def endDual : ((A) ⟶ (A)) ≃ₗ[k] Module.Dual k (s.induced k).val :=
  (LinearAdjunction.homEquiv k b _ _).trans <|
    (dualEquiv k (KernelOrbit.onUnit k b s.normal)).trans (V).dualMap

local notation "E" => s.endDual k a b

theorem endDual_apply (f : A ⟶ A) (x : (s.induced k).val) :
    E f x = scalar k (V x ≫ F.map f ≫ e) := rfl

theorem endDual_one (f : A ⟶ A) :
    E f 1 = 1 ↔ MonObj.one (X := A) ≫ f = MonObj.one (X := A) := by
  rw [endDual_apply,right_one,assoc,← scalar_id k D, (scalar k).injective.eq_iff,
    ← ε_η F, cancel_epi (ε F)]
  rw [← (b.homEquiv _ _).symm.injective.eq_iff]
  change _ ↔ F.map (_ ≫ _) ≫ e = F.map _ ≫ e
  rw [F.map_comp,assoc,one_counit]

theorem endDual_mul (f : A ⟶ A) :
    (∀ x y, E f (x * y) = E f x * E f y) ↔
      MonObj.mul (X := A) ≫ f = (f ⊗ₘ f) ≫ MonObj.mul (X := A) := by
  let t := KernelOrbit.onUnit k b s.normal
  let p (l : (A) ⊗ (A) ⟶ A) := μ F (A) (A) ≫ F.map l ≫ e
  have inj : Function.Injective p := by
    intro l m eq
    exact (b.homEquiv _ _).symm.injective ((cancel_epi (μ F (A) (A))).mp eq)
  let r (l : (A) ⊗ (A) ⟶ A) (x y : (s.induced k).val) :=
    scalar k ((λ_ (U)).inv ≫ (V x ⊗ₘ V y) ≫ p l)
  have test (l m : (A) ⊗ (A) ⟶ A) : (∀ x y, r l x y = r m x y) ↔ l = m := by
    refine ⟨fun h => inj (KernelOrbit.pure_ext k t t ?_),by rintro rfl; exact fun _ _ => rfl⟩
    intro v w
    obtain ⟨x,rfl⟩ := (V).surjective v
    obtain ⟨y,rfl⟩ := (V).surjective w
    exact (scalar k).injective (h x y)
  rw [← test]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  unfold r p
  simp only [endDual_apply,right_mul,F.map_comp,assoc]
  erw [← μ_natural_assoc,mul_counit,μ_δ_assoc,tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc,assoc,assoc,← unitors_equal,scalar_tensor,assoc (V x),assoc (V y),assoc,assoc]
  rfl

/-- No assumption on splitting or commutativity is needed. -/
def endCharacters : End (B₀) ≃ ((s.induced k).val →ₐ[k] k) where
  toFun f := AlgHom.ofLinearMap (E f.asHom.hom)
    ((s.endDual_one k a b _).mpr (IsMonHom.one_hom _))
    ((s.endDual_mul k a b _).mpr (IsMonHom.mul_hom _))
  invFun χ := by
    let f := (E).symm χ.toLinearMap
    have eq : E f = χ.toLinearMap := (E).apply_symm_apply _
    let : IsMonHom f := {
      one_hom := (s.endDual_one k a b f).mp (by rw [eq]; exact map_one χ)
      mul_hom := (s.endDual_mul k a b f).mp (by rw [eq]; exact map_mul χ) }
    exact End.of ⟨f⟩
  left_inv f := End.ext (Mon.Hom.ext ((E).symm_apply_apply f.asHom.hom))
  right_inv χ := by
    apply AlgHom.toLinearMap_injective
    exact (E).apply_symm_apply χ.toLinearMap

end CatLib.TensorExactSequence
