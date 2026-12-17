/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:56:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalBlockRestrictedDiagonal

/-! # Equal local categorical dimensions across a rectangular block (§11) -/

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

variable {u v} [Simple U] [Simple V]
variable (J : Block u v) [Simple J] (E : ClosedSimpleClasses ℂ (Block u u))

/-- Test an ambient object of the rectangular block for membership in EJ. -/
theorem translate_mem_iff (mem : E.property (homObj J J)) (K : Block u v) :
    LocalTrace.orbit (LocalTrace.underlying E) J.obj K.obj ↔ E.property (homObj J K) := by
  let := SimpleClass.fintype ℂ B
  let := simple_underlying u v J
  let s := (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) J.obj).some
  refine (LocalTrace.orbit_iff J.property K.property.2 (HasRightDual.exact (X := J.obj))
    (reversePairing s) (LocalTrace.underlying_end E J.property mem)).trans ?_
  exact ⟨fun h => h.choose_spec,fun h => ⟨(homObj J K).property,h⟩⟩

/-- The sum in the simple basis of the original rectangular block. -/
theorem categoricalDim_block_sum [Fintype (SimpleClass M)] (mem : E.property (homObj J J))
    (s : ∀ i : SimpleClass M, i.rep.obj ≅ (doubleDual A).obj i.rep.obj) :
    E.categoricalDim = ∑ i : SimpleClass M, if E.property (homObj J i.rep)
      then blockNormOfIso ℂ u v (s i) else 0 := by
  rw [categoricalDim_orbit J E mem, restricted_sum u v _
    (LocalTrace.orbit_supported (fun _ h => h.choose) J.property) s]
  exact Finset.sum_congr rfl fun i _ => if_congr (translate_mem_iff J E mem i.rep) rfl rfl

/-- Duality on two restricted orbits forces equality of their categorical
dimensions. The support criterion only uses membership of internal Homs. -/
theorem restricted_symmetry (F : ClosedSimpleClasses ℂ (Block v v))
    (h : E.property (homObj J J))
    (k : F.property (homObj (opposite J) (opposite J)))
    (e : ∀ K : M, E.property (homObj J K) ↔
      F.property (homObj (opposite J) (opposite K))) :
    E.categoricalDim = F.categoricalDim := by
  rw [categoricalDim_orbit J E h, categoricalDim_orbit (opposite J) F k]
  refine restricted_opposite u v _ _
    (LocalTrace.orbit_supported (fun _ t => t.choose) J.property)
    (LocalTrace.orbit_supported (fun _ t => t.choose) (opposite J).property) ?_
  intro K
  exact (translate_mem_iff J E h K).trans ((e K).trans
    (translate_mem_iff (opposite J) F k (opposite K)).symm)

/-- Section 11. For a simple J in any nonzero rectangular block of a
complex multifusion category, ⟨JJ*⟩ and ⟨J*J⟩ have equal categorical
dimension. This includes equal supporting unit summands. -/
theorem opposite_local_categoricalDim :
    (Local.generated (homObj J J)).categoricalDim =
      (Local.generated (homObj (opposite J) (opposite J))).categoricalDim :=
  restricted_symmetry J _ _ (Local.mem_generated _) (Local.mem_generated _)
    (fun K => generated_opposite_iff J K)

end CatLib.Frobenius.LocalBlock
