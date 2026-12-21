/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 14:52:43 +08:00
-/
module

public import CatLib.FusionCategory.Witt.CentralFunctor
public import CatLib.TensorCategory.ExactSequence.Central.Projection
public import CatLib.TensorCategory.Distinguished.DoubleAdjoint
public import CatLib.CategoryTheory.Monoidal.Duality.PerfectEvaluation

/-! # Perfect associative pairings on the induced unit algebra -/

@[expose] public section
noncomputable section
namespace CatLib.TensorFunctor
open CategoryTheory MonoidalCategory Functor.Monoidal Functor.OplaxMonoidal Category MonObj Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

section
variable {B D : Type*} [Category* B] [Category* D] [MonoidalCategory B] [MonoidalCategory D]
    [RigidCategory B] {F : B ⥤ D} [F.Monoidal] {I : D ⥤ B} (a : F ⊣ I)
local notation "A" => Mon.X (inducedUnitAlgebra a)

theorem project_action {T : B} (f : T ⟶ A) :
    (project a T).hom ≫ I.map ((a.homEquiv T (𝟙_ D)).symm f) = f ▷ A ≫ μ[A] := by
  let e := a.counit.app (𝟙_ D)
  apply (a.homEquiv _ _).symm.injective
  rw [a.homEquiv_naturality_right_symm]
  have u : F.map μ[A] ≫ e = δ F A A ≫ (e ⊗ₘ e) ≫ (λ_ (𝟙_ D)).hom := by
    apply (cancel_epi (Functor.LaxMonoidal.μ F A A)).mp
    rw [Functor.Monoidal.μ_δ_assoc]
    exact inducedUnit_mul_counit a
  change (F.map (project a T).hom ≫ a.counit.app (F.obj T)) ≫ F.map f ≫ e =
    F.map (f ▷ A ≫ μ[A]) ≫ e
  rw [project_counit,F.map_comp,assoc (F.map _),u,← δ_natural_left_assoc,assoc,assoc]
  unfold e
  rw [unitors_equal,tensorHom_def',assoc (_ ◁ _)]
  erw [rightUnitor_naturality,← whisker_exchange_assoc,rightUnitor_naturality_assoc]
  rfl

theorem perfect_of_counit (t : A ⟶ 𝟙_ B)
    (h : ∀ L, Function.Bijective (fun f : L ⟶ 𝟙_ D => I.map f ≫ t)) :
    PerfectEvaluation (μ[A] ≫ t) := by
  intro T
  have w := (project a T).symm.homFromEquiv.bijective.comp
    ((h (F.obj T)).comp (a.homEquiv T (𝟙_ D)).symm.bijective)
  change Function.Bijective (fun f : T ⟶ I.obj (𝟙_ D) => f ▷ I.obj (𝟙_ D) ≫ μ[A] ≫ t)
  convert w using 1
  funext f
  change _ = (project a T).hom ≫ I.map ((a.homEquiv T (𝟙_ D)).symm f) ≫ t
  rw [← assoc (project a T).hom,project_action a f,assoc]
  rfl
end

variable (k : Type*) [Field k] {B D : Type*} [Category* B] [Category* D]
    [FiniteTensorCategory k B] [FiniteTensorCategory k D]
    {F : B ⥤ D} [F.Monoidal] [F.Additive] [F.Linear k] [F.PreservesMonomorphisms]
    {I : D ⥤ B} (a : F ⊣ I) [PreservesFiniteColimits I]

include k in
theorem perfect_of_unimodular [IsAlgClosed k] (h : IsUnimodularCategory B)
    (g : IsUnimodularCategory D) :
    ∃ t : I.obj (𝟙_ D) ⟶ 𝟙_ B, PerfectEvaluation (μ[(inducedUnitAlgebra a).X] ≫ t) := by
  obtain ⟨t,p⟩ := exists_relative_counit k a (Radford.pairing k h) (Radford.pairing k g)
  exact ⟨t,perfect_of_counit a t p⟩

end CatLib.TensorFunctor
