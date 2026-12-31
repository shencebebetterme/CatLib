/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 14:46:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CircularPaths

/-! # Commuting rotations of separated clusters -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

open CatLib.PlaneConfiguration PathGeometry Travel Topology
open scoped unitInterval
variable {X Q : Type} [TopologicalSpace X] [Group Q]

variable {a : Ordered n} {c : Fin n → ℂ} {m : ℕ} {T : Reading (Ordered n) Q}


def Apart (a : Ordered n) (c : Fin n → ℂ) : Prop :=
  ∀ i j, c i ≠ c j → ‖a.val i - c i‖ + ‖a.val j - c j‖ < ‖c i - c j‖

def DiskOrders (T : Reading (Ordered n) Q) (m : ℕ) : Prop :=
  ∀ {a : Ordered n} {A : Set (Fin n)} {d : ℂ} (h : Separated a A d), walk T (turn h) ^ m = 1

namespace Apart

variable (h : Apart a c)

include h in
theorem separates (d : ℂ) : Separated a {i | c i = d} d := by
  intro i hi j hj
  change c i = d at hi
  subst d
  have e := h i j (Ne.symm hj)
  have t := dist_triangle (c i) (a.val j) (c j)
  simp only [dist_eq_norm] at t
  rw [norm_sub_rev (c i) (a.val j)] at t
  exact lt_of_add_lt_add_right (e.trans_le t)

def move (a : Ordered n) (c : Fin n → ℂ) (u : ℂ → Circle) (i : Fin n) :=
  c i + (u (c i) : ℂ) * (a.val i - c i)

theorem norm_move (u : ℂ → Circle) (i : Fin n) :
    ‖move a c u i - c i‖ = ‖a.val i - c i‖ := by simp [move]

include h in
theorem move_inj (u : ℂ → Circle) : Injective (move a c u) := by
  intro i j e
  by_cases eq : c i = c j
  · apply a.property
    simpa [move,eq] using e
  have t := dist_triangle (c i) (move a c u i) (c j)
  simp only [dist_eq_norm] at t
  rw [norm_sub_rev (c i) (move a c u i),norm_move,e,norm_move] at t
  exact ((h i j eq).not_ge t).elim

def orbit (h : Apart a c) (u : ℂ → Circle) : Ordered n := ⟨_,h.move_inj u⟩

theorem continuous_orbit {w : X → ℂ → Circle} (l : ∀ d, Continuous (fun x => w x d)) :
    Continuous fun x => h.orbit (w x) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact continuous_const.add ((continuous_subtype_val.comp (l (c i))).mul continuous_const)

def onSet (h : Apart a c) (S : Finset ℂ) : C(Circle,Ordered n) where
  toFun t := h.orbit fun d => if d ∈ S then t else 1
  continuous_toFun := h.continuous_orbit fun d => by
    by_cases hd : d ∈ S <;> simp [hd] <;> fun_prop

theorem onSet_order (disk : DiskOrders T m) (S : Finset ℂ) : around T (h.onSet S) ^ m = 1 := by
  induction S using Finset.induction_on with
  | empty =>
    have e : h.onSet ∅ = ContinuousMap.const _ a := by
      ext t i
      simp [onSet,orbit,move]
    rw [e,around_const,one_pow]
  | @insert d S hd ih =>
    have t : around T (h.onSet {d}) = walk T (turn (h.separates d)) := by
      apply walk_ext
      intro s
      apply Subtype.ext
      funext i
      change move a c (fun v => if v ∈ ({d} : Finset ℂ) then round s else 1) i =
        swivel a {i | c i = d} d (circuit s) i
      by_cases e : c i = d <;> simp [move,swivel,e,round_value]
    let w (p : Circle × Circle) (y : ℂ) := if y = d then p.1 else if y ∈ S then p.2 else 1
    have cont : Continuous fun p => h.orbit (w p) := h.continuous_orbit fun y => by
      by_cases e : y = d <;> by_cases l : y ∈ S <;> simp [e,l,w,continuous_fst,continuous_snd]
      fun_prop
    refine around_split T ⟨_,cont⟩ ?_ ?_ ?_ (t ▸ disk (h.separates d)) ih
    · intro u
      apply congrArg h.orbit
      funext y
      simp [w]
    · intro u
      apply congrArg h.orbit
      funext y
      by_cases e : y = d <;> simp [w,e,hd]
    intro u
    apply congrArg h.orbit
    funext y
    by_cases e : y = d <;> simp [w,e]

def all (h : Apart a c) : C(Circle,Ordered n) where
  toFun t := h.orbit fun _ => t
  continuous_toFun := h.continuous_orbit (fun _ => continuous_id)

theorem all_order (disk : DiskOrders T m) : around T h.all ^ m = 1 := by
  have e : h.all = h.onSet (Finset.univ.image c) := by
    ext t i
    simp [all,onSet,orbit,move]
  rw [e]
  exact h.onSet_order disk _

end Apart

def spinAll (z : Circle) (a : Ordered n) : Ordered n :=
  ⟨fun i => z.val * a.val i,fun _ _ e => a.property (mul_left_cancel₀ z.coe_ne_zero e)⟩

theorem continuous_spinAll {z : X → Circle} {a : X → Ordered n}
    (u : Continuous z) (v : Continuous a) : Continuous fun x => spinAll (z x) (a x) :=
  (continuous_pi fun i => (continuous_subtype_val.comp u).mul
    ((continuous_apply i).comp v.subtype_val)).subtype_mk _

@[simp] theorem spinAll_one (a : Ordered n) : spinAll 1 a = a :=
  Subtype.ext (funext fun _ => one_mul _)

def whole (a : Ordered n) : C(Circle,Ordered n) :=
  ⟨fun t => spinAll t a,continuous_spinAll continuous_id continuous_const⟩

theorem whole_order (disk : DiskOrders T m) (a : Ordered n) : around T (whole a) ^ m = 1 := by
  have h : Separated a univ 0 := fun _ _ j hj => (hj (mem_univ _)).elim
  have e : around T (whole a) = walk T (turn h) := by
    apply walk_ext
    intro t
    apply Subtype.ext
    funext i
    change (round t).val * a.val i = swivel a univ 0 (circuit t) i
    simp [swivel,← round_value]
  rw [e]
  exact disk h

theorem counter_order (disk : DiskOrders T m) (h : Apart a c) {F : C(Circle,Ordered n)}
    (e : ∀ t i, (F t).val i = (t:ℂ)⁻¹ * (c i + t.val * (a.val i - c i))) :
    around T F ^ m = 1 := by
  let U : C(Circle × Circle,Ordered n) :=
    ⟨fun u => spinAll u.2⁻¹ (h.all u.1),
      continuous_spinAll continuous_snd.inv (h.all.continuous.comp continuous_fst)⟩
  have back : around T (backwards (whole a)) ^ m = 1 := by
    rw [around_backwards,inv_pow,whole_order disk,inv_one]
  refine around_split T U ?_ ?_ ?_ (h.all_order disk) back
  · intro t; change spinAll (1 : Circle)⁻¹ _ = _; rw [inv_one,spinAll_one]
  · intro t
    change spinAll t⁻¹ (h.all 1) = spinAll t⁻¹ a
    exact congrArg _ (Subtype.ext (funext fun i => by simp [Apart.all,Apart.orbit,Apart.move]))
  intro t
  exact Subtype.ext (funext fun i => (e t i).symm)

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
