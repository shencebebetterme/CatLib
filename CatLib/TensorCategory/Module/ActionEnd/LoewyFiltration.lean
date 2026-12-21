/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 14:44:05 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Loewy
public import CatLib.TensorCategory.Module.ActionEnd.SymmetricForms

/-! # The radical filtration in Rex and the induced filtration on forms -/

@[expose] public section
noncomputable section
namespace CatLib.Loewy
open CategoryTheory Limits Category ActionEnd
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable (k : Type*) [Field k] {M : Type*} [Category* M] [Abelian M] [Linear k M]
    [FiniteAbelianCategory k M]


theorem exists_stage (X : M) : ∃ n : ℕ, stage k n X := by
  obtain ⟨s⟩ := LocallyFinite.finite_length k X
  induction s with
  | zero z => exact ⟨0,z⟩
  | snoc T ht simple _ ih =>
    obtain ⟨n,h⟩ := ih
    have e := kills k (IsFiniteSemisimple.of_simple T.X₃) T.g
    let := ht.mono_f
    let f := ht.exact.lift _ e
    let : Mono f := mono_of_mono_fac (ht.exact.lift_f _ e)
    exact ⟨n+1,(stage k (M := M) n).prop_of_mono f h⟩

theorem uniform : ∃ n : ℕ, ∀ X : M, stage k n X := by
  obtain ⟨P,_,sep⟩ := FiniteAbelianCategory.exists_projective_separator (C := M) k
  obtain ⟨n,h⟩ := exists_stage k P
  refine ⟨n,fun X => ?_⟩
  let f := biproduct.desc (Module.finBasis k (P ⟶ X))
  let : Epi f := FiniteRightAdjoint.epi_basisDesc k P X sep
  apply (stage k (M := M) n).prop_of_epi f
  rw [stage_iff]
  apply biproduct.hom_ext
  intro i
  rw [← inclusion_natural,(stage_iff k n P).mp h,comp_zero,zero_comp]

/-- Stabilization can only occur when the filtration is exhaustive. -/
theorem stabilization {n : ℕ} (h : stage k (M := M) (n+1) ≤ stage k n) :
    ∀ X : M, stage k n X := by
  obtain ⟨w,hw⟩ := uniform k (M := M)
  have r (i : ℕ) : stage k (M := M) (n+i+1) ≤ stage k (n+i) := by
    induction i with
    | zero => exact h
    | succ i j => exact fun X => j ((rad k M).obj X)
  have t (i : ℕ) : stage k (M := M) (n+i) ≤ stage k n := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (r i).trans ih
  exact fun X => t w X (monotone k (Nat.le_add_left _ _) X (hw X))

section
variable (n : ℕ)
local notation "L" => stage k (M := M) n
open ProjectiveEvaluation MonoidalCategory
attribute [local instance] ProjectiveEvaluation.abelian

/-- Shimizu's radical power inclusion in Rex is the kernel of the capital
quotient in Rex. Evaluation at a general object need not preserve this kernel. -/
def ideal : kernel (quotient k L) ⟶ 𝟙_ (RightExactLinearFunctor k M M) :=
  kernel.ι (quotient k L)

instance ideal_mono : Mono (ideal k (M := M) n) := by unfold ideal; infer_instance

/-- At every projective object, the subobject agrees with the ordinary
iterated radical. -/
theorem ideal_projective (P : M) [Projective P] :
    letI := mono_app (ideal k (M := M) n) P
    Subobject.mk ((ideal k (M := M) n).hom.app P) = Subobject.mk (inclusion k n P) := by
  let := mono_app (ideal k (M := M) n) P
  let := (ProjectiveEvaluation.adj k M P).isRightAdjoint
  let q := quotient k L
  let F := ev k M P
  rw [kernel_cap]
  exact Subobject.mk_eq_mk_of_comm _ _ (asIso (kernelComparison q F))
    (kernelComparison_comp_ι q F)

end

universe v
section
open MonoidalCategory
variable {k : Type v} [Field k] {C D : Type*} [Category.{v} C] [Category.{v} D]
    [FiniteTensorCategory k C] [Abelian D] [Linear k D] [MonoidalLeftAction C D]
    [LinearModuleCategory C D k] [FiniteAbelianCategory k D] [IsAlgClosed k]
    (ex : IsExactModuleAction C D)
attribute [local instance] ProjectiveEvaluation.abelian

abbrev functions (k : Type v) [Field k] (C D : Type*) [Category.{v} C] [Category.{v} D]
    [FiniteTensorCategory k C] [Abelian D] [Linear k D] [MonoidalLeftAction C D]
    [LinearModuleCategory C D k] [FiniteAbelianCategory k D] (n : ℕ) :=
  (subcategoryEnd k C (stage k (M := D) n)).X ⟶ 𝟙_ C

/-- The actual n-th layer of Theorem 6.9. -/
def filteredForms (n : ℕ) :
    functions k C D n ≃ₗ[k] vanishing k (ideal k n) (nakayama (k := k) ex) :=
  subcategoryForms k C D ex (stage k n)

variable (k C D) in
def level (n : ℕ) : Submodule k (ClassFunctions k C D) :=
  LinearMap.range (Linear.leftComp k (𝟙_ C) (reduction k C (stage k (M := D) n)))

include ex in
theorem layer_injective (n : ℕ) : Function.Injective
    (fun f : functions k C D n => reduction k C (stage k n) ≫ f) := by
  let := reduction_epi k C (stage k n) ex
  exact fun _ _ e => (cancel_epi _).mp e

omit [IsAlgClosed k] in
variable (k C D) in
theorem increasing : Monotone (level k C D) := by
  intro m n e f hf
  obtain ⟨g,rfl⟩ := hf
  let u := monotone k (M := D) e
  refine ⟨(restrictEnd k C _ _ u).hom ≫ g,?_⟩
  exact (assoc _ _ _).symm.trans (congrArg (· ≫ g) (reduction_fac k C _ _ u))

omit [IsAlgClosed k] in
variable (k C D) in
theorem exhaustive : ∃ n, level k C D n = ⊤ := by
  obtain ⟨n,h⟩ := uniform k (M := D)
  let L := stage k (M := D) n
  let a := (rightExactLinear k D D).ι.map (quotient k L)
  let (X : D) : IsIso (a.app X) := quotient_iso k L (h X)
  let : IsIso a := NatIso.isIso_of_isIso_app a
  let := isIso_of_reflects_iso (quotient k L) (rightExactLinear k D D).ι
  let : IsIso (reduction k C L) := (right k C D).map_isIso (quotient k L)
  refine ⟨n,top_unique (fun f _ => ⟨inv (reduction k C L) ≫ f,?_⟩)⟩
  exact IsIso.hom_inv_id_assoc _ _

end
end CatLib.Loewy
