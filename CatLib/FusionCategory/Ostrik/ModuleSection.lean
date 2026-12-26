/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Bicategory.HomModule.Carrier
public import CatLib.FusionCategory.Ostrik.Multifusion

@[expose] public section
open CatLib
/-! # Evaluations with linear sections -/

universe w v u v' u' w'

open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CatLib.TensorCategory.Ostrik

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [AdmitsMultifusion k C]

variable (C) in
include k in
/-- A semisimple module category over a multifusion category has a generator `m`, its algebra `A` of
internal endomorphisms, and a section of the evaluation that is linear over `A`. -/
theorem exists_module_section (N : Type u') [Category.{v'} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction C N] [ActionLinear k C N] [AdmitsFiniteAbelian k N] [HasSimpleBiproducts N] :
    ∃ (m : N) (A : C) (q : A ⊗ A ⟶ A) (e : A ⊙ₗ m ⟶ m) (s : m ⟶ A ⊙ₗ m),
      (∀ d : N, ∃ X : C, Nonempty (Retract d (X ⊙ₗ m))) ∧
      (∀ X : C, Function.Bijective fun g : X ⟶ A => g ⊵ₗ m ≫ e) ∧
      q ⊵ₗ m ≫ e = (αₗ A A m).hom ≫ A ⊴ₗ e ≫ e ∧ s ≫ e = 𝟙 m ∧
      e ≫ s = A ⊴ₗ s ≫ (αₗ A A m).inv ≫ q ⊵ₗ m := by
  have : MonoidalPreadditive C := AdmitsMultitensor.monoidalPreadditive k
  obtain ⟨m, hgen⟩ := exists_generator_of_isFiniteAbelian k (C := C) (M := N)
  have ih : ∀ n : N, InternalHom C m n := fun n => (nonempty_internalHom k m n).some
  obtain ⟨rig⟩ := (inferInstance : AdmitsMultitensor k C).rigid
  obtain ⟨Dat, hDat⟩ := exists_averagingDatum_of_isMultifusion k C
  obtain ⟨q, hqn, hq⟩ := exists_natural_section_ev k ih hgen
  obtain ⟨σ, hσ₁, hσ₂, hσ₃⟩ := exists_action_section_ev k ih
    (fun U => ⟨Uᘁ, ⟨inferInstance⟩⟩) Dat hDat (fun X n => isIso_tau ih X (Xᘁ) n) q hqn hq
  refine ⟨m, (ih m).obj, InternalHom.comp (ih m) (ih m) (ih m), (ih m).ev, σ m, fun d => ?_,
    fun X => ?_, InternalHom.comp_ev (ih m) (ih m) (ih m), hσ₁ m, ?_⟩
  · obtain ⟨X, i, r, hir⟩ := hgen d
    exact ⟨X, ⟨i, r, hir⟩⟩
  · exact (funext fun g : X ⟶ (ih m).obj => InternalHom.homEquiv_symm_apply (ih m) g) ▸
      ((ih m).homEquiv X).symm.bijective
  · rw [hσ₂ (ih m).ev, hσ₃ (ih m).obj m, homActIso_hom, comp_eq_tau_comp_ihomMap_ev,
      comp_actionHomLeft]
    simp only [Category.assoc]

end CatLib.TensorCategory.Ostrik
