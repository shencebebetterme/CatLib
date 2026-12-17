/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:55:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalBlockRestrictedSum
public import CatLib.FusionCategory.Frobenius.LocalBlockRestrictedOrbit
public import CatLib.FusionCategory.Frobenius.LocalBlockConjugation
public import CatLib.FusionCategory.Frobenius.LocalTraceDivisibility
public import CatLib.FusionCategory.Dimension.CategoricalCentralizer

/-! # Categorical dimension of a restricted block orbit -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalBlock
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits BlockMorita
open scoped Classical MonoidalLeftAction
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {A : Type*} [Category* A] [MultifusionCategory ℂ A]
    {U V : A} (u : Retract U (𝟙_ A)) (v : Retract V (𝟙_ A))
local notation "B" => Block u u
local notation "M" => Block u v
local notation "P" => block u v

open FusionCenter
attribute [local instance] blockFusion oppositeSimple
variable [Simple U] [Simple V]

/-- Compute the intrinsic categorical dimension by summing in the ambient block. -/
theorem restricted_diagonal (E : ClosedSimpleClasses ℂ B) :
    restrictedDimension u u (LocalTrace.underlying E) = E.categoricalDim := by
  let := SimpleClass.fintype ℂ B
  let t (i : SimpleClass B) : i.rep.obj ≅ (doubleDual A).obj i.rep.obj := (semisimple_iso_doubleDual ℂ
    (IsMultifusionCategory.semisimple (k := ℂ)) i.rep.obj).some
  rw [restricted_sum u u _ (fun _ h => h.choose) t,
    E.categoricalDim_eq_sum (simpleDoubleDualIso ℂ), ← Finset.sum_subtype _
      (by simp : ∀ i, i ∈ Finset.univ.filter E.mem ↔ E.mem i)
      (fun i => squaredNormOfIso ℂ (simpleDoubleDualIso ℂ i)), Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine if_congr ?_ (diagonal_norm i.rep _ (t i)).symm rfl
  rw [← E.simple_rep]
  exact ⟨fun h => h.choose_spec, fun h => ⟨i.rep.property,h⟩⟩

variable {u v}
variable (J : Block u v) [Simple J] (E : ClosedSimpleClasses ℂ (Block u u))
    (mem : E.property (homObj J J))

omit [Simple J] in
private theorem hom_mem_iff (K : Block u v) :
    E.property (homObj K J) ↔ E.property (homObj J K) := by
  let := SimpleClass.fintype ℂ B
  exact ⟨fun h => E.isTensor.of_iso (homObjDual K J) (E.isTensor.dual h).2,
    fun h => E.isTensor.of_iso (homObjDual J K) (E.isTensor.dual h).2⟩

include mem in
/-- The left orbit EJ and right orbit J*E are interchanged by duality. -/
theorem orbit_dual_iff (K : Block u v) :
    LocalTrace.orbit (LocalTrace.underlying E) J.obj K.obj ↔
      rightOrbit (J.objᘁ : A) (LocalTrace.underlying E) (opposite K).obj := by
  let := SimpleClass.fintype ℂ B
  let := simple_underlying u v J
  let h := LocalTrace.underlying_end E J.property mem
  let s := (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) J.obj).some
  refine (LocalTrace.orbit_iff J.property K.property.2 (HasRightDual.exact (X := J.obj))
    (reversePairing s) h).trans (Iff.trans ?_ (rightOrbit_iff u v _ J.property _ h K.obj K.property.2).symm)
  exact ⟨fun a => ⟨(homObj K J).property,(hom_mem_iff J E K).mpr a.choose_spec⟩,
    fun a => ⟨(homObj J K).property,(hom_mem_iff J E K).mp a.choose_spec⟩⟩

include mem in
/-- The dimension of E is the sum of the squared norms of the simple
objects in the restricted orbit EJ. -/
theorem categoricalDim_orbit :
    E.categoricalDim =
      restrictedDimension u v (LocalTrace.orbit (LocalTrace.underlying E) J.obj) := by
  let := SimpleClass.fintype ℂ B
  let := simple_underlying u v J
  have he : LocalTrace.underlying E ≤ block u u := fun _ h => h.choose
  rw [← restricted_diagonal u E,
    restricted_orbit u v J.obj J.property _ he (LocalTrace.underlying_end E J.property mem)]
  exact (restricted_opposite u v _ _ (LocalTrace.orbit_supported he J.property)
    (rightOrbit_supported u v J.property he) (orbit_dual_iff J E mem)).symm

end CatLib.Frobenius.LocalBlock
