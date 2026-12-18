/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 11:32:52 +08:00
-/
module

public import CatLib.TensorCategory.Module.Dimension.Internal
public import CatLib.TensorCategory.Module.Irreducible

/-! # Normalization of internal Hom dimensions via projective covers

For each m the sum of [m,Pᵢ] [m,Sᵢ] in FP dimension is the global FP
dimension times the dimension of [m,m]. This uses one variable of the
internal Hom and does not require identifying the dual module category.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace ModuleWeight
open ModuleInternalHom

variable (k : Type*) [Field k] [IsAlgClosed k] {C M : Type*} [Category* C]
    [Category* M] [FiniteTensorCategory k C] [Abelian M] [Linear k M]
    [FiniteAbelianCategory k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]

omit [FiniteAbelianCategory k M] in
theorem projective_sum [Fintype (SimpleClass M)] (Q : SimpleProjectiveCovers M)
    (F : M ⥤ C) [F.Additive] (T : M) [Projective T] :
    fpDim k (F.obj T) = ∑ j : SimpleClass M,
      (Module.finrank k (T ⟶ j.rep) : ℝ) * fpDim k (F.obj (Q.obj j)) := by
  let V := fun a : (j : SimpleClass M) × Fin (Module.finrank k (T ⟶ j.rep)) => Q.obj a.1
  have : PreservesBiproduct V F := by
    refine ⟨fun hb => ⟨isBilimitOfTotal _ ?_⟩⟩
    simp_rw [F.mapBicone_π,F.mapBicone_ι,← F.map_comp]
    erw [← F.map_sum,← F.map_id,IsBilimit.total hb]
  let e := F.mapIso (Q.decomposition k (split_of_isAlgClosed M k) T) ≪≫ F.mapBiproduct V
  rw [fpDim_iso k e,fpDim_biproduct,Fintype.sum_sigma]
  simp [V]

variable {m : M} {H : M → C} (t : ∀ n, ModuleInternalHom C m n (H n))

omit [FiniteAbelianCategory k M] in
include t in
theorem normalization [Fintype (SimpleClass M)] (Q : SimpleProjectiveCovers M)
    (ex : IsExactModuleAction C M) :
    globalFPDim k C * fpDim k (H m) =
      ∑ j : SimpleClass M, fpDim k (H (Q.obj j)) * fpDim k (H j.rep) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let P := SimpleProjectiveCovers.choose k C
  have step (i : SimpleClass C) :
      fpDim k (P.obj i) * fpDim k (H m) = ∑ j : SimpleClass M,
        (Module.finrank k (P.obj i ⟶ H j.rep) : ℝ) * fpDim k (H (Q.obj j)) := by
    let : Projective (P.obj i ⊙ₗ m) := ex _ (P.isCover i).projective _
    rw [← (internal k t).act]
    refine (projective_sum k Q (functor t) (P.obj i ⊙ₗ m)).trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    let : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
    have e := LinearAdjunction.homEquiv k (actionAdjunction t) (P.obj i) j.rep
    rw [show Module.finrank k (P.obj i ⊙ₗ m ⟶ j.rep) =
      Module.finrank k (P.obj i ⟶ H j.rep) from e.finrank_eq.symm]
    rfl
  rw [globalFPDim_eq_sum,Finset.sum_mul]
  change (∑ i : SimpleClass C, fpDim k i.rep * fpDim k (P.obj i) * fpDim k (H m)) = _
  simp_rw [mul_assoc,step,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [P.fpDim_sum_hom k (H j.rep),Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end ModuleWeight

universe v
variable (k : Type*) [Field k] {C M : Type*} [Category.{v} C]
    [Category.{v} M] [FiniteTensorCategory k C] [Abelian M] [Linear k M]
    [FiniteAbelianCategory k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]

omit [FiniteAbelianCategory k M] in
theorem IsIndecomposableModuleCategory.transitive (h : IsIndecomposableModuleCategory k C M)
    (ex : IsExactModuleAction C M) : TransitiveAction C M := by
  intro m hm n
  obtain ⟨X,f,ep⟩ := ModuleInternalHom.generator_of_reachable k ex (h.reachable k ex) hm n
  exact ⟨X,_,𝟙 _,f,inferInstance,ep⟩

end CatLib
