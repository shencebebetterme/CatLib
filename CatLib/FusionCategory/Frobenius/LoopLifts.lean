/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:47:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AnalyticMonodromy
public import CatLib.FusionCategory.Frobenius.PathCoordinates

/-! # The endpoint transformation under a free homotopy -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Travel

open MulOpposite PathGeometry
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → pathClass

variable {X Y G Q : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group G] [Group Q]
    {f : Y → X} [MulAction G Y] {x y z : X}

variable {g : G} (C : IsQuotientCoveringMap f G)

/-- Some lift terminates at the indicated translate of its starting point. -/
def Moves (p : Path x x) (g : G) : Prop :=
  ∃ v : f ⁻¹' {x}, C.isCoveringMap.monodromy (pathClass p) v = C.toPermFiber x g v

theorem from_lift {p : Path x x} (l : C(I,Y)) (m : f ∘ l = p)
    (e : l 1 = g • l 0) : Moves C p g := by
  have a : f (l 0) = x := (congrFun m 0).trans p.source
  exact ⟨⟨l 0,a⟩,Subtype.ext ((C.isCoveringMap.monodromy_eq_apply_one m rfl).trans e)⟩

theorem loop_moves (p : Path x x) (v : f ⁻¹' {x}) :
    Moves C p (Transport.loops C v (op (FundamentalGroup.fromPath (pathClass p)))) :=
  ⟨v,Subtype.ext C.unop_fundamentalGroupToMulOpposite_smul.symm⟩

variable {C} {p : Path x x}

theorem Moves.lift (h : Moves C p g) :
    ∃ l : C(I,Y), f ∘ l = p ∧ l 1 = g • l 0 := by
  obtain ⟨v,m⟩ := h
  obtain ⟨l,e,z,_⟩ := Transport.follow C v p
  exact ⟨_,e,by rw [z,← C.isCoveringMap.monodromy_eq_apply_one e z,m]; rfl⟩

theorem Moves.along {q : Path y y} {r : Path x y} (h : Moves C p g)
    (e : Fills r q p r) : Moves C q g := by
  obtain ⟨v,m⟩ := h
  refine ⟨C.isCoveringMap.monodromy (pathClass r) v,?_⟩
  have a := Path.Homotopic.Quotient.eq.mpr e.homotopic
  rw [← C.isCoveringMap.monodromy_trans_apply,← Path.Homotopic.Quotient.mk_trans,a,Path.Homotopic.Quotient.mk_trans,
    C.isCoveringMap.monodromy_trans_apply,m,C.monodromy_toPermFiber]

theorem Moves.power (h : Moves C p g) (v : f ⁻¹' {x})
    (π : G →* Q) {m : ℕ} (e : π g ^ m = 1) :
    π (Transport.loops C v (op (FundamentalGroup.fromPath (pathClass p)))) ^ m = 1 := by
  obtain ⟨w,u⟩ := h
  obtain ⟨a,rfl⟩ := C.exists_toPermFiber_eq w v
  have t : C.fundamentalGroupToMulOpposite w (FundamentalGroup.fromPath (pathClass p)) = op g :=
    C.fundamentalGroupToMulOpposite_apply_eq_iff.mpr (congrArg Subtype.val u.symm)
  simp only [Transport.loops,MonoidHom.coe_mk,OneHom.coe_mk,unop_op,
    C.fundamentalGroupToMulOpposite_toPermFiber,t,map_mul,map_inv,conj_pow,e,mul_one,mul_inv_cancel]

end Travel

end CatLib.Frobenius.External.Companion.Specialization
