/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:17:13 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pointed.Sphere
public import CatLib.TwoCategory.StateSum.Pointed.Invariant

/-! # The closed four-sphere and change of group -/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open Pointed.Pentagon

namespace Sphere

private def ordered : Chain (Fin 6) :=
  ([0,1,2,3,4,5] : List (Fin 6)).map (facet id true)

private theorem perm : ordered.Perm sphere := by
  apply List.Perm.map
  apply List.perm_of_nodup_nodup_toFinset_eq (by decide) (Finset.nodup_toList _)
  rw [Finset.toList_toFinset]
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
private theorem cycle : Closed ordered := by
  unfold Closed
  decide

/-- The fifteen pairs of incident tetrahedra have opposite signs. -/
theorem closed : Closed sphere := by
  exact ((perm.flatMap_right (fun c => faces c true)).symm.trans cycle).trans
    (perm.flatMap_right (fun c => faces c false))

def presentation : Presentation := ⟨Fin 6,sphere,closed⟩

universe v
variable {G k : Type v} [Group G] [Fintype G] [Field k] [CharZero k]

/-- For any fourth cohomology class the standard sphere has partition
function `1 / |G|`. -/
theorem ofClass (a : groupCohomology (trivialAssociatorCoefficients G kˣ) 4) :
    Presentation.ofClass G k a (Quot.mk _ presentation) = (Fintype.card G : k)⁻¹ := by
  obtain ⟨x,rfl⟩ := (gaugeClasses G kˣ).surjective a
  induction x using Quotient.ind with
  | _ M =>
    change Presentation.ofClass G k M.cocycle.cohomologyClass _ = _
    rw [Presentation.ofClass_apply]
    exact value M

end Sphere

open scoped Classical

variable {G H V k : Type*} [Group G] [Group H] [Field k]

def pushColor (C : Chain V) (p : G →* H) (g : Color C G) : Color C H where
  val := push p g.val
  property := by
    constructor
    · intro c hc i j l
      unfold push
      rw [← map_mul,g.property.flat c hc i j l]
    · intro x y h e
      unfold push
      rw [g.property.outside x y h e,map_one]

def regrade (C : Chain V) (e : G ≃* H) : Color C G ≃ Color C H where
  toFun := pushColor C e.toMonoidHom
  invFun := pushColor C e.symm.toMonoidHom
  left_inv _ := Subtype.ext (funext fun _ => funext fun _ => e.symm_apply_apply _)
  right_inv _ := Subtype.ext (funext fun _ => funext fun _ => e.apply_symm_apply _)

/-- Invariance under a monoidal biequivalence of the scalar skeletons,
allowing both the group and the pentagonator to change. -/
theorem Z_biequivalence [Fintype G] [Fintype H] [Fintype V]
    {M : Model G kˣ} {N : Model H kˣ} (E : MonoidalBiequivalence M N)
    {C : Chain V} (h : Closed C) : Z M C = Z N C := by
  unfold Z
  rw [Fintype.card_congr E.iso.toEquiv]
  congr 1
  exact Fintype.sum_equiv (regrade C E.iso) _ _
    (fun g => congrArg Units.val (gauge_closed E.gauge h g.property.flat))

end CatLib.TwoCategory.StateSum
