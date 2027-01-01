/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:51:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.MovingSum

/-! # A simultaneous pole with pairwise distinct leading terms
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open CatLib.PlaneConfiguration PathGeometry Travel Topology
open Shrinking Filter
open scoped unitInterval
variable {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))} {Q : Type} [Group Q]
    {m : ℕ} {V : ValuationSubring ℂ} {k : Type} [Field k]
    {j : k →+* IsLocalRing.ResidueField V}
    {A : Set (Fin n)} {a : Ordered n} {u : Punctured}
    {v : Fin n → k} {s : k}
variable (hn : 0 < n) {T : Reading (Colored H) Q}

theorem all_inside (a : Ordered n) : Separated a univ 0 :=
  fun _ _ _ h => (h (mem_univ _)).elim

def revolve (u : Punctured) : Path u u where
  toFun t := ⟨u.val * (round t : ℂ),mul_ne_zero u.2 (Circle.coe_ne_zero _)⟩
  continuous_toFun := (continuous_const.mul round.continuous.subtype_val).subtype_mk _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

def reciprocal (r : Radius) (t : I) : ℂ := radial (fun s => (circuit s)⁻¹) r t

theorem reciprocal_ne (r t) : reciprocal r t ≠ 0 :=
  radial_ne (fun _ => inv_ne_zero (circuit_ne_zero _)) _ _

theorem reciprocal_limit : Converges towards (fun l => reciprocal (radius l)) 0 :=
  radial_limit ((continuous_circuit.comp continuous_subtype_val).inv₀ fun _ => circuit_ne_zero _)

theorem continuous_reciprocal :
    Continuous (fun p : Radius × I => reciprocal p.1 p.2) :=
  (Complex.continuous_ofReal.comp continuous_fst.subtype_val).mul
    ((continuous_circuit.comp continuous_snd.subtype_val).inv₀ fun _ => circuit_ne_zero _)

def expand (a : Ordered n) (r : Radius) (t : I) : Ordered n :=
  ⟨fun i => a.val i / reciprocal r t,fun _ _ h => a.2 ((div_left_inj' (reciprocal_ne r t)).mp h)⟩

def expandSum (u : Punctured) (r : Radius) (t : I) : Punctured :=
  ⟨u.val / reciprocal r t,div_ne_zero u.2 (reciprocal_ne r t)⟩

def grow (a : Ordered n) (u : Punctured) (r : Radius) (t : I) : Space n :=
  normalize hn (expand a r t) (expandSum u r t)

theorem continuous_grow (a : Ordered n) (u : Punctured) :
    Continuous (fun v : Radius × I => grow hn a u v.1 v.2) :=
  continuous_normalize hn
    ((continuous_pi fun _ => continuous_const.div continuous_reciprocal fun _ =>
      reciprocal_ne _ _).subtype_mk _)
    ((continuous_const.div continuous_reciprocal fun _ => reciprocal_ne _ _).subtype_mk _)

theorem grow_initial (a : Ordered n) (u : Punctured) (t) :
    grow hn a u initial t = withSum hn (turn (all_inside a)) (revolve u) t := by
  have h : reciprocal initial t = (circuit t)⁻¹ := by
    change ((1:ℝ):ℂ) * _ = _
    simp
  apply congrArg₂ (normalize hn)
  · apply Subtype.ext
    funext i
    change a.val i / reciprocal initial t = (turn _ t).val i
    rw [h,div_inv_eq_mul,turn_val,swivel_val,ite_eq_left (mem_univ _),mul_comm]
  apply Subtype.ext
  change u.val / reciprocal initial t = u.val * (round t : ℂ)
  rw [h,div_inv_eq_mul,round_value]

theorem grow_closed (a : Ordered n) (u : Punctured) (r) :
    grow hn a u r 1 = grow hn a u r 0 := by
  have e : reciprocal r 1 = reciprocal r 0 := by simp [reciprocal,radial]
  apply congrArg₂ (normalize hn)
  · apply Subtype.ext
    funext i
    exact congrArg (a.val i / ·) e
  exact Subtype.ext (congrArg (u.val / ·) e)


/-- At infinity the constant form vanishes relative to the other forms. -/
def pole (n : ℕ) : Set (Form n) := {none}

theorem pole_shrinks_to (C : Cluster univ v s) (values : ∀ i, Reduces j (a.val i) (v i))
    (sum : Reduces j u.val s) :
    ShrinksTo V j (pole n) (terms univ v s)
      (withSum hn (turn (all_inside a)) (revolve u)) := by
  apply contract_to (grow hn a u) (continuous_grow hn _ _) (grow_closed hn _ _) (grow_initial hn _ _)
  refine ⟨C.nonzero,fun l => reciprocal (radius l),fun l => reciprocal (radius l),
    fun _ => reciprocal_ne _,fun _ => reciprocal_ne _,reciprocal_limit,?_⟩
  rintro (_|(_|e))
  · simp only [terms,map_one,form,pole,mem_singleton_iff,ite_true,one_mul]
    exact Residual.one.congr fun l t => (div_self (reciprocal_ne _ _)).symm
  · apply (sum.const towards).congr
    intro l t
    simp only [form,pole,mem_singleton_iff,reduceCtorEq,ite_false,div_one]
    rw [show ∑ i, (grow hn a u (radius l) t).val i = u.val / reciprocal (radius l) t from
      shift_sum hn (expand a (radius l) t) (expandSum u (radius l) t).val]
    rw [div_mul_cancel₀ _ (reciprocal_ne _ _)]
  simp only [terms,edgeTerm,mem_univ,ite_true]
  apply ((values e.val.1).sub (values e.val.2)).const towards |>.congr
  intro l t
  simp only [form,pole,mem_singleton_iff,reduceCtorEq,ite_false,div_one]
  rw [show (grow hn a u (radius l) t).val e.val.1 - (grow hn a u (radius l) t).val e.val.2 =
    a.val e.val.1 / reciprocal (radius l) t - a.val e.val.2 / reciprocal (radius l) t from
    shift_diff (expand a (radius l) t) (expandSum u (radius l) t).val _ _]
  rw [← sub_div,div_mul_cancel₀ _ (reciprocal_ne _ _)]

theorem pole_once (e : Edge n) : Once (withSum hn (turn (all_inside a)) (revolve u)) (diff e) := by
  refine ⟨_,sub_ne_zero.mpr (a.2.ne e.2),fun t => ?_⟩
  change (shift (turn (all_inside a) t) (revolve u t).val).val e.val.1 -
    (shift (turn (all_inside a) t) (revolve u t).val).val e.val.2 = _
  rw [shift_diff,turn_val,swivel_val,swivel_val,ite_eq_left (mem_univ _),
    ite_eq_left (mem_univ _),← mul_sub,mul_comm]
  rfl

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
