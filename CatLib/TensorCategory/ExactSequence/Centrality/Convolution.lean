/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 14:43:28 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.Scheme.Multiplication
public import CatLib.TensorCategory.ExactSequence.Centrality.SplitCriterion
public import CatLib.LinearAlgebra.SplitSemisimple

/-! # The algebra of functions attached to a normal dominant tensor functor -/

@[expose] public section
noncomputable section
namespace CatLib.TensorFunctor
open CategoryTheory Limits MonoidalCategory Category
open Functor.OplaxMonoidal
open scoped Bimonad
set_option backward.isDefEq.respectTransparency false
universe u

variable (k : Type u) [Field k] {C : Type (u+1)} {D : Type*} [Category.{u} C] [Category.{u} D]
    [TensorCategory k C] [TensorCategory k D] {F : C ⥤ D}
    [F.Monoidal] [F.Additive] [IsTensorFunctor k F] {L : D ⥤ C} (a : L ⊣ F)
    (n : IsNormalTensorFunctor F) (d : DominantBySubobjects F)

local notation "T" => a.toMonad
local notation "U" => 𝟙_ D

def kernelCoordinates : (kernelHopf k a n d).val ≃ₗ[k] ((T).obj (U) ⟶ U) := by
  let := (kernel k F).isMonoidal
  let := (kernel k F).tensorCategory k
  let := finite_kernel k a n d
  let : FiniteTensorCategory k (tensorKernel F).FullSubcategory := { }
  let := (kernel k F).tensor_inclusion k
  exact (TensorExactSequence.of_kernel n d).inducedHom k a

local notation "Φ" => kernelCoordinates k a n d

theorem kernelCoordinates_mul (x y : (kernelHopf k a n d).val) :
    letI := a.leftAdjointOplaxMonoidal
    Φ (x * y) = (T).map (λ_ (U)).inv ≫ δ (T).toFunctor (U) (U) ≫
      (Φ x ⊗ₘ Φ y) ≫ (λ_ (U)).hom := by
  let := a.leftAdjointOplaxMonoidal
  let := (kernel k F).isMonoidal
  let := (kernel k F).tensorCategory k
  let := finite_kernel k a n d
  let : FiniteTensorCategory k (tensorKernel F).FullSubcategory := { }
  let := (kernel k F).tensor_inclusion k
  exact (TensorExactSequence.of_kernel n d).induced_mul k a x y

theorem kernel_commutative :
    letI := a.leftAdjointOplaxMonoidal
    Bimonad.Cocommutative (T) → ∀ x y : (kernelHopf k a n d).val, x * y = y * x := by
  let := a.leftAdjointOplaxMonoidal
  intro h x y
  apply (Φ).injective
  rw [kernelCoordinates_mul,kernelCoordinates_mul]
  have e := congrArg (fun f => f ≫ Φ y) (h (Φ x) (U))
  simp only [assoc,← leftUnitor_naturality,← rightUnitor_naturality] at e
  rw [MonoidalCategory.tensorHom_def,tensorHom_def' (Φ y)]
  have m : (λ_ (U)).inv = (ρ_ (U)).inv := by monoidal
  simpa only [assoc,unitors_equal,m] using! e

/-- Corollary 4.25, construction from the original Wedderburn condition. -/
theorem of_split_semisimple (s : IsSplitSemisimpleAlgebra k (kernelHopf k a n d).val) :
    letI := a.leftAdjointOplaxMonoidal
    Bimonad.Cocommutative (T) →
      ∃ (G : Type) (_ : Group G) (_ : Fintype G), Equivariantization k F G := by
  let := a.leftAdjointOplaxMonoidal
  intro h
  obtain ⟨m,⟨e⟩⟩ := s.functions (kernel_commutative k a n d h)
  exact equivariantization_of_split k a n d e h

end CatLib.TensorFunctor
