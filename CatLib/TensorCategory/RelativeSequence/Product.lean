/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 11:37:31 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Action

/-! # Factoring dimension functions through an exterior product -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace ModuleWeight
variable (k : Type*) [Field k] [IsAlgClosed k] {C M : Type*} [Category* C]
    [Category* M] [FiniteTensorCategory k C] [Abelian M] [Linear k M]
    [FiniteAbelianCategory k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]

open ModuleInternalHom

variable {m : M} {H : M → C} (t : ∀ n, ModuleInternalHom C m n (H n))

omit [FiniteAbelianCategory k M] in
include t in
theorem end_pos (hm : ¬ IsZero m) : 0 < fpDim k (H m) := by
  apply fpDim_of_nonzero k
  intro z
  let : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  let e := actingHomEquiv (t m) (𝟙_ C)
  have eq : (λₗ[C] m).hom = 0 := by
    rw [← e.apply_symm_apply (λₗ[C] m).hom,z.eq_of_tgt (e.symm _) 0]
    exact homEquiv_zero _
  exact hm (IsZero.of_epi_eq_zero (λₗ[C] m).hom eq)

include t in
theorem positive_internal (tr : TransitiveAction C M) (hm : ¬ IsZero m) :
    Positive k C (fun n => fpDim k (H n)) := by
  have a := internal k t
  obtain ⟨d,b⟩ := exists_positive (C := C) (M := M) k
  obtain ⟨c,hc⟩ := proportional a b tr
  have pos : 0 < c := pos_of_mul_pos_left ((hc m) ▸ end_pos k t hm) (b.pos hm).le
  refine { toSubadditive := a, pos := ?_, add := ?_ }
  · intro n hn
    exact (hc n).symm ▸ mul_pos pos (b.pos hn)
  · intro S h
    simp only [hc,b.add S h,mul_add]

end ModuleWeight

namespace RelativeSequence
open ModuleWeight

universe l v
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {T : DeligneTensorProduct.{v,max (v+1) l} k C M N}

variable (e : Extends i T) {d : N → ℝ} (b : Positive k B d)

omit [LinearModuleCategory A M k] [i.Additive] [i.Monoidal] [IsTensorFunctor k i] in
include e b in
theorem Extends.exterior (tr : TransitiveAction B N) (X : C) (m : M) :
    d (T.tensor.obj.obj (X,m)) = fpDim k X * d ((slice T).obj m) := by
  let F := Prod.sectL C m ⋙ T.tensor.obj
  let : F.Additive := T.tensor.additiveLeft m
  let : PreservesFiniteLimits F := T.preservesFiniteLimits_left m
  let : PreservesFiniteColimits F := (T.tensor.property.1 m).1
  refine commuting b tr F ?_ X
  intro Y
  obtain ⟨R,a,l,c,comm,t⟩ := e.translate Y
  exact ⟨R,a,l,c,comm,fun Z => t Z m⟩

omit [LinearModuleCategory A M k] [LinearModuleCategory B N k] in
include e b in
theorem Extends.restrict_weight :
    Subadditive k A (fun m => d ((slice T).obj m)) := by
  let : (slice T).Additive := T.tensor.additiveRight _
  let : PreservesFiniteLimits (slice T) := T.preservesFiniteLimits_right _
  let : PreservesFiniteColimits (slice T) := (T.tensor.property.2 _).1
  refine ⟨fun f => b.iso ((slice T).mapIso f),fun z => b.zero ((slice T).map_isZero z),
    fun S h => b.le _ (h.map_of_exact (slice T)),fun X m => ?_⟩
  rw [← b.iso (e.restrict X m).some,b.act,(IsTensorFunctor.toQuasiTensorStructure k i).finiteFPDim_map k]

include e b in
theorem Extends.factor (tr : TransitiveAction B N) (ta : TransitiveAction A M)
    {a : M → ℝ} (p : Positive k A a) :
    ∃ r : ℝ, ∀ X m, d (T.tensor.obj.obj (X,m)) = fpDim k X * (r * a m) := by
  obtain ⟨r,h⟩ := proportional (e.restrict_weight b) p ta
  exact ⟨r,fun X m => (e.exterior b tr X m).trans (congrArg (_ * ·) (h m))⟩

end RelativeSequence
end CatLib
