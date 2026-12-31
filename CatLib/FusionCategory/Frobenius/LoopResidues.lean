/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:54:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LoopLimits

/-! # Residues of convergent paths and the limit ideal -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed.Loops

open Filter Topology Shrinking
open scoped unitInterval
variable {α β : Type} {v : Filter α} {u : Ultrafilter β}

variable {a b : ℂ} {x y z : Curves u}

namespace HasLimit

theorem const (a : ℂ) :
    HasLimit (curve u (fun _ => ContinuousMap.const I a)) a :=
  limit_iff.mpr fun _ => tendsto_const_nhds

theorem zero : HasLimit (0 : Curves u) 0 := const _
theorem one : HasLimit (1 : Curves u) 1 := const _

theorem unique (h : HasLimit x a) (t : HasLimit x b) : a = b := by
  obtain ⟨x,rfl,h⟩ := h
  exact tendsto_nhds_unique (h 0) ((limit_iff.mp t) 0)

theorem add (h : HasLimit x a) (t : HasLimit y b) : HasLimit (x+y) (a+b) := by
  obtain ⟨x,rfl,h⟩ := h
  obtain ⟨y,rfl,t⟩ := t
  exact ⟨x+y,map_add _ _ _,fun s => (h s).add (t s)⟩

theorem mul (h : HasLimit x a) (t : HasLimit y b) : HasLimit (x*y) (a*b) := by
  obtain ⟨x,rfl,h⟩ := h
  obtain ⟨y,rfl,t⟩ := t
  exact ⟨x*y,map_mul _ _ _,fun s => (h s).mul (t s)⟩

theorem divide (h : HasLimit x a) (t : HasLimit y b) (ne : b ≠ 0) (e : z*y = x) :
    HasLimit z (a/b) := by
  obtain ⟨x,rfl,h⟩ := h
  obtain ⟨y,rfl,t⟩ := t
  obtain ⟨z,rfl⟩ := germ_surj (u : Filter β) z
  refine ⟨z,rfl,fun s => ((h s).div (t s) ne).congr' ?_⟩
  have ev : ∀ᶠ i in (u : Filter β), z i * y i = x i := Germ.coe_eq.mp e
  filter_upwards [ev,(t s).eventually_ne ne] with i hi hy
  exact (div_eq_iff hy).mpr (DFunLike.congr_fun hi (s i)).symm

theorem nonzero (h : HasLimit x a) (ne : a ≠ 0) :
    ∃ y, HasLimit y a⁻¹ ∧ x*y = 1 := by
  obtain ⟨x,rfl,h⟩ := h
  let y : β → C(I,ℂ) := fun i => if m : ∀ t, x i t ≠ 0 then
    ⟨fun t => (x i t)⁻¹,(x i).continuous.inv₀ m⟩ else 0
  have eq : curve u x * curve u y = 1 := by
    apply Germ.coe_eq.mpr
    filter_upwards [uniform h (isOpen_ne.mem_nhds ne)] with i hi
    change ∀ t, x i t ≠ 0 at hi
    unfold y
    rw [dite_eq_left hi]
    exact ContinuousMap.ext (fun t => mul_inv_cancel₀ (hi t))
  refine ⟨_,?_,eq⟩
  rw [← one_div]
  exact one.divide ⟨x,rfl,h⟩ ne ((mul_comm _ _).trans eq)

end HasLimit

def Vanishes (x : Samples v u) : Prop := Germ.LiftPred (fun x => HasLimit x 0) x

def Leading (x : Samples v u) : Prop := Germ.LiftPred (fun x => ∃ a, a ≠ 0 ∧ HasLimit x a) x

variable {r s : Samples v u}

theorem Vanishes.zero : Vanishes (0 : Samples v u) := Germ.liftPred_const HasLimit.zero

theorem Vanishes.add (h : Vanishes r) (t : Vanishes s) : Vanishes (r+s) := by
  obtain ⟨x,rfl⟩ := germ_surj v r
  obtain ⟨y,rfl⟩ := germ_surj v s
  apply Germ.liftPred_coe.mpr
  filter_upwards [Germ.liftPred_coe.mp h,Germ.liftPred_coe.mp t] with i a b
  simpa only [zero_add] using a.add b

theorem Vanishes.mul (h : Vanishes s) (t : r ∈ often v (Limits u)) : Vanishes (r*s) := by
  obtain ⟨x,rfl⟩ := germ_surj v r
  obtain ⟨y,rfl⟩ := germ_surj v s
  apply Germ.liftPred_coe.mpr
  filter_upwards [Germ.liftPred_coe.mp h,(often_mem _).mp t] with i a b
  obtain ⟨c,e⟩ := limits_iff.mp b
  simpa only [mul_zero] using e.mul a

theorem Leading.mem (h : Leading r) : r ∈ often v (Limits u) := by
  obtain ⟨x,rfl⟩ := germ_surj v r
  exact (often_mem _).mpr ((Germ.liftPred_coe.mp h).mono (by
    rintro i ⟨a,_,t⟩; exact limits_iff.mpr ⟨a,t⟩))

theorem Leading.unit (h : Leading r) : IsUnit r := by
  obtain ⟨x,rfl⟩ := germ_surj v r
  let y (i) := if c : ∃ z, x i * z = 1 then c.choose else 0
  refine IsUnit.of_mul_eq_one (Germ.coeRingHom v y) (Germ.coe_eq.mpr ?_)
  filter_upwards [Germ.liftPred_coe.mp h] with i hi
  obtain ⟨a,ne,t⟩ := hi
  obtain ⟨z,_,e⟩ := t.nonzero ne
  have c : ∃ z, x i * z = 1 := ⟨z,e⟩
  change x i * y i = 1
  rw [show y i = c.choose from dite_eq_left c]
  exact c.choose_spec

theorem Leading.divide {w : Samples v u} (h : Leading r) (t : Leading s) (e : w*s = r) :
    Leading w := by
  obtain ⟨x,rfl⟩ := germ_surj v r
  obtain ⟨y,rfl⟩ := germ_surj v s
  obtain ⟨z,rfl⟩ := germ_surj v w
  apply Germ.liftPred_coe.mpr
  have eq : ∀ᶠ i in v, z i * y i = x i := Germ.coe_eq.mp e
  filter_upwards [Germ.liftPred_coe.mp h,Germ.liftPred_coe.mp t,eq] with i a b c
  obtain ⟨m,m0,l⟩ := a
  obtain ⟨n,n0,k⟩ := b
  exact ⟨_,div_ne_zero m0 n0,l.divide k n0 c⟩

theorem Leading.mul (h : Leading r) (t : Leading s) : Leading (r*s) := by
  obtain ⟨x,rfl⟩ := germ_surj v r
  obtain ⟨y,rfl⟩ := germ_surj v s
  apply Germ.liftPred_coe.mpr
  filter_upwards [Germ.liftPred_coe.mp h,Germ.liftPred_coe.mp t] with i a b
  obtain ⟨m,m0,l⟩ := a
  obtain ⟨n,n0,k⟩ := b
  exact ⟨_,mul_ne_zero m0 n0,l.mul k⟩

theorem Leading.one : Leading (1 : Samples v u) :=
  Germ.liftPred_const ⟨_,one_ne_zero,HasLimit.one⟩

theorem Leading.exclusive [v.NeBot] (h : Leading r) : ¬ Vanishes r := by
  intro t
  obtain ⟨x,rfl⟩ := germ_surj v r
  obtain ⟨i,⟨a,n,d⟩,b⟩ := ((Germ.liftPred_coe.mp h).and (Germ.liftPred_coe.mp t)).exists
  exact n (d.unique b)

theorem split {U : Ultrafilter α} {x : Samples (U : Filter α) u}
    (h : x ∈ often (U : Filter α) (Limits u)) : Vanishes x ∨ Leading x := by
  obtain ⟨x,rfl⟩ := germ_surj _ x
  apply Or.imp Germ.liftPred_coe.mpr Germ.liftPred_coe.mpr
  apply Ultrafilter.eventually_or.mp
  filter_upwards [(often_mem _).mp h] with i hi
  obtain ⟨a,t⟩ := limits_iff.mp hi
  by_cases e : a = 0
  · exact .inl (e ▸ t)
  exact .inr ⟨a,e,t⟩

end Mixed.Loops

end CatLib.Frobenius.External.Companion.Specialization
