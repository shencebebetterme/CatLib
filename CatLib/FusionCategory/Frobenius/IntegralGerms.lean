/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:52:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ShrinkingPoints
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Order.Filter.Germ.Basic

/-! # Monic equations in rings of germs -/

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
open Polynomial
variable {R : Type} [CommRing R] {A : Subring R}

def Closed (A : Subring R) : Prop := ∀ x : R, IsIntegral A x → x ∈ A

theorem Closed.root [Nontrivial R] (h : Closed A) {P : R[X]} (mon : P.Monic)
    (s : ∀ i, P.coeff i ∈ A) {x : R} (e : eval x P = 0) : x ∈ A := by
  obtain ⟨Q,rfl,_,m⟩ := lifts_and_degree_eq_and_monic
    ((lifts_iff_coeff_lifts _ (f := A.subtype)).mpr fun i => ⟨⟨_,s i⟩,rfl⟩) mon
  rw [eval_map] at e
  exact h _ ⟨Q,m,e⟩

theorem germ_surj (v : Filter α) :
    Surjective (Germ.coeRingHom v : (α → R) →+* Germ v R) :=
  fun x => x.inductionOn fun a => ⟨a,rfl⟩

theorem closed_of_lift {S : Type} [CommRing S] {f : R →+* S} [Nontrivial S]
    (onto : Surjective f) {D : Subring S}
    (h : ∀ (P : R[X]), P.Monic → (∀ i, f (P.coeff i) ∈ D) →
      ∀ x, f (eval x P) = 0 → f x ∈ D) : Closed D := by
  rintro x ⟨P,hp,r⟩
  obtain ⟨Q,e,_,m⟩ := lifts_and_degree_eq_and_monic
    ((lifts_iff_coeff_lifts (P.map D.subtype) (f := f)).mpr fun _ => onto _) (hp.map D.subtype)
  obtain ⟨x,rfl⟩ := onto x
  apply h Q m
  · intro i
    rw [← coeff_map,e,coeff_map]
    exact (P.coeff i).2
  rw [← eval_map_apply,e,eval_map]
  exact r

variable [Nontrivial R] [v.NeBot]

/-- A finite modification off the filter can be removed by replacing the
bad indices with one good index, in both the coefficients and the root. -/
theorem germ_closed {D : Subring (Germ v R)}
    (h : Closed (D.comap (Germ.coeRingHom v))) : Closed D := by
  refine closed_of_lift (germ_surj v) fun P m s x e => ?_
  have ev : ∀ᶠ i in v, (eval x P) i = 0 := Germ.coe_eq.mp e
  obtain ⟨a,ha⟩ := ev.exists
  have : Nonempty α := ⟨a⟩
  let τ := fun i => if (eval x P) i = 0 then i else a
  let k : (α → R) →+* (α → R) := RingHom.pi fun i => Pi.evalRingHom _ (τ i)
  have eq (y) : Germ.coeRingHom v (k y) = Germ.coeRingHom v y :=
    Germ.coe_eq.mpr (ev.mono fun i hi => show y (τ i) = y i by simp [τ,hi])
  rw [← eq x]
  apply h.root (m.map k)
  · intro i
    rw [coeff_map,Subring.mem_comap,eq]
    exact s _
  rw [eval_map_apply]
  ext i
  change eval x P (τ i) = 0
  unfold τ
  split <;> assumption

def often (v : Filter α) (A : Subring R) : Subring (Germ v R) where
  carrier := {x | Germ.LiftPred (· ∈ A) x}
  one_mem' := Germ.liftPred_const A.one_mem
  zero_mem' := Germ.liftPred_const A.zero_mem
  neg_mem' := by
    intro a
    induction a using Germ.inductionOn with | _ a =>
      exact fun h => Germ.liftPred_coe.mpr ((Germ.liftPred_coe.mp h).mono fun _ m => A.neg_mem m)
  add_mem' := by
    intro a b
    refine Germ.inductionOn₂ a b ?_
    intro x y hx hy
    exact Germ.liftPred_coe.mpr (((Germ.liftPred_coe.mp hx).and (Germ.liftPred_coe.mp hy)).mono
      fun _ m => A.add_mem m.1 m.2)
  mul_mem' := by
    intro a b
    refine Germ.inductionOn₂ a b ?_
    intro x y hx hy
    exact Germ.liftPred_coe.mpr (((Germ.liftPred_coe.mp hx).and (Germ.liftPred_coe.mp hy)).mono
      fun _ m => A.mul_mem m.1 m.2)

omit [Nontrivial R] [v.NeBot] in
theorem often_mem (a : α → R) :
    Germ.coeRingHom v a ∈ often v A ↔ ∀ᶠ i in v, a i ∈ A := Germ.liftPred_coe

theorem Closed.often_closed (h : Closed A) : Closed (often v A) := by
  refine closed_of_lift (germ_surj v) fun P m s x e => ?_
  have ev : ∀ᶠ i in v, (eval x P) i = 0 := Germ.coe_eq.mp e
  apply (often_mem _).mpr
  filter_upwards [ev,(eventually_all_finset P.support).mpr
    (fun j _ => (often_mem _).mp (s j))] with i hi c
  let π : (α → R) →+* R := Pi.evalRingHom _ i
  refine h.root (m.map π) ?_ (show Polynomial.eval (π x) (P.map π) = 0 from (eval_map_apply π x).trans hi)
  intro j
  rw [coeff_map]
  by_cases hj : j ∈ P.support
  · exact c j hj
  rw [notMem_support_iff.mp hj,map_zero]
  exact A.zero_mem

end Mixed.Loops

end CatLib.Frobenius.External.Companion.Specialization
