/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:48:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LoopLifts
public import CatLib.FusionCategory.Frobenius.ClusterBraids

/-! # Transport in quotients of deck groups -/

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

/-- Read paths from left to right as in the braid group convention. -/
abbrev Reading (X Q : Type) [TopologicalSpace X] [Group Q] :=
  PathGeometry.Transport X Qᵐᵒᵖ

def walk (T : Reading X Q) (p : Path x y) : Q := (T.along p).unop

theorem walk_ext (T : Reading X Q) {x' y' : X} {p : Path x y} {q : Path x' y'}
    (e : ∀ t, p t = q t) : walk T p = walk T q := congrArg unop (T.along_ext e)

@[simp] theorem walk_refl (T : Reading X Q) (x) : walk T (Path.refl x) = 1 := by simp [walk]

@[simp] theorem walk_trans (T : Reading X Q) (p : Path x y) (q : Path y z) :
    walk T (p.trans q) = walk T p * walk T q := by simp [walk]

@[simp] theorem walk_symm (T : Reading X Q) (p : Path x y) :
    walk T p.symm = (walk T p)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← walk_trans]
  exact (congrArg unop (T.along_homotopic (Path.Homotopic.symm_trans p))).trans (walk_refl _ _)

theorem square (T : Reading X Q) {w : X} {p : Path x y} {q : Path y z}
    {r : Path x w} {s : Path w z} (h : Fills p q r s) :
    walk T p * walk T q = walk T r * walk T s := by
  rw [← walk_trans,← walk_trans]
  exact congrArg unop (T.along_homotopic h.homotopic)

theorem transfer (T : Reading X Q) {p : Path x x} {q : Path y y} {r : Path x y}
    (h : Fills r q p r) {m : ℕ} (e : walk T q ^ m = 1) : walk T p ^ m = 1 := by
  have t := (eq_mul_inv_iff_mul_eq.mpr (square T h).symm)
  rw [t,conj_pow,e,mul_one,mul_inv_cancel]

def read (T : Reading X Q) (x : X) : (FundamentalGroup X x)ᵐᵒᵖ →* Q where
  toFun a := ((T.loops x) a.unop).unop
  map_one' := by simp
  map_mul' a b := by simp

theorem read_loop (T : Reading X Q) (p : Path x x) :
    read T x (op (FundamentalGroup.fromPath (pathClass p))) = walk T p := rfl

variable (C : IsQuotientCoveringMap f G)

def pick (x : X) : f ⁻¹' {x} :=
  ⟨(C.toIsQuotientMap.surjective x).choose,(C.toIsQuotientMap.surjective x).choose_spec⟩

def delta (p : Path.Homotopic.Quotient x y) : G :=
  C.fiberEquivGroup (pick C y) (C.isCoveringMap.monodromy p (pick C x))

theorem delta_smul (p : Path.Homotopic.Quotient x y) :
    C.toPermFiber y (delta C p) (pick C y) = C.isCoveringMap.monodromy p (pick C x) :=
  Subtype.ext (C.fiberEquivGroup_smul_self _)

theorem delta_trans (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    delta C (p.trans q) = delta C p * delta C q := by
  apply C.isCancelSMul.right_cancel _ _ (pick C z).val
  rw [mul_smul,← C.toPermFiber_apply_apply_coe,delta_smul,
    ← C.toPermFiber_apply_apply_coe _ (delta C q),delta_smul,
    ← C.toPermFiber_apply_apply_coe,← C.monodromy_toPermFiber,delta_smul,
    C.isCoveringMap.monodromy_trans_apply]

variable (π : G →* Q)

def record : Reading X Q where
  label p := op (π (delta C p))
  refl x := by
    have e := delta_trans C (Path.Homotopic.Quotient.refl x) (Path.Homotopic.Quotient.refl x)
    rw [Path.Homotopic.Quotient.refl_trans] at e
    have t := (mul_eq_left.mp e.symm)
    rw [t,map_one,op_one]
  trans p q := by rw [delta_trans,map_mul,op_mul]

theorem record_surj [PathConnectedSpace Y] (sur : Surjective π) (x : X) :
    Surjective (read (record C π) x) :=
  sur.comp (Transport.onto C (pick C x))

theorem record_power {g : G} {p : Path x x} (h : Moves C p g)
    {m : ℕ} (e : π g ^ m = 1) : walk (record C π) p ^ m = 1 :=
  h.power (pick C x) π e

end Travel

end CatLib.Frobenius.External.Companion.Specialization
