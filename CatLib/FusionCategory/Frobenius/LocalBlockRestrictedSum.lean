/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:54:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalBlockRestrictedMatrix

/-! # Transporting restricted sums under duality -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalBlock
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits BlockMorita
open scoped Classical MonoidalLeftAction CatLib.SerreSubcategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {A : Type*} [Category* A] [MultifusionCategory ℂ A]
    {U V : A} (u : Retract U (𝟙_ A)) (v : Retract V (𝟙_ A))
local notation "B" => Block u u
local notation "M" => Block u v
local notation "P" => block u v

variable [Simple U] [Simple V] (E F : ObjectProperty A)
    [E.IsStableUnderRetracts] [F.IsStableUnderRetracts]

omit [MultifusionCategory ℂ A] in
theorem iff_of_iso {X Y : A} (e : X ≅ Y) : E X ↔ E Y :=
  ⟨E.prop_of_retract (Retract.ofIso e.symm), E.prop_of_retract (Retract.ofIso e)⟩

/-- Restrict a block sum by testing membership inside the block's own
simple set. No choice of a pivotal structure is needed. -/
theorem restricted_sum [Fintype (SimpleClass M)] (he : E ≤ block u v)
    (s : ∀ i : SimpleClass M, i.rep.obj ≅ (doubleDual A).obj i.rep.obj) :
    restrictedDimension u v E =
      ∑ i : SimpleClass M, if E i.rep.obj then blockNormOfIso ℂ u v (s i) else 0 := by
  let := SimpleClass.fintype ℂ A
  let f (i : SimpleClass A) := if E i.rep then blockNorm ℂ u v i else 0
  have hz : ∑ i : {t : SimpleClass A // ¬ block u v t.rep}, f i.val = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    exact ite_eq_right (fun h => i.property (he _ h))
  change ∑ i, f i = _
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => block u v i.rep) f, hz, add_zero]
  symm
  refine Fintype.sum_equiv (labelsEquiv u v) _ _ ?_
  intro i
  have e := labelsEquiv_rep u v i
  have n : blockNorm ℂ u v (labelsEquiv u v i).val = blockNormOfIso ℂ u v (s i) :=
    norm_iso u v e _ (s i)
  simp only [f,iff_of_iso E e,n]

/-- Opposite dual-closed supports contribute equal restricted sums. -/
theorem restricted_opposite (he : E ≤ block u v) (hf : F ≤ block v u)
    (h : ∀ K : M, E K.obj ↔ F (opposite K).obj) :
    restrictedDimension u v E = restrictedDimension v u F := by
  let := finite u v
  let := finite v u
  let := SimpleClass.fintype ℂ M
  let := SimpleClass.fintype ℂ (Block v u)
  let s (J : A) := (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) J).some
  rw [restricted_sum u v E he (fun i => s i.rep.obj), restricted_sum v u F hf (fun i => s i.rep.obj)]
  refine Fintype.sum_equiv (oppositeEquiv u v) _ _ ?_
  intro i
  let := simple_underlying v u (oppositeEquiv u v i).rep
  let := simple_underlying u v i.rep
  have e : (oppositeEquiv u v i).rep.obj ≅ (opposite i.rep).obj :=
    (block v u).ι.mapIso (oppositeEquiv_rep u v i)
  rw [h, iff_of_iso F e]
  exact congrArg (fun x => if F (opposite i.rep).obj then x else 0)
    ((norm_dual u v (s i.rep.obj)).symm.trans
      (norm_iso v u e (s (oppositeEquiv u v i).rep.obj) (dualIso (s i.rep.obj)).symm).symm)

end CatLib.Frobenius.LocalBlock
