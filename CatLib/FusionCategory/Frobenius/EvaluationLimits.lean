/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:00:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CoordinateDescent
public import Mathlib.Order.Filter.FilterProduct

/-! # Evaluation spaces in a limit of finite fields -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Evaluation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Filter
variable {T I D B K : Type} [Field K] {u : Ultrafilter T}
local notation "Ω" => Germ (u : Filter T) K
local notation "π₀" => Germ.coeRingHom (R := K) (u : Filter T)

theorem choose_eventually {Y : Type} [Nonempty Y] {P : T → Y → Prop}
    (e : ∀ᶠ t in (u : Filter T), ∃ y, P t y) :
    ∃ y : T → Y, ∀ᶠ t in (u : Filter T), P t (y t) := by
  have h (t : T) : ∃ y, (∃ z, P t z) → P t y := by
    by_cases z : ∃ y, P t y
    · exact ⟨_,fun _ => z.choose_spec⟩
    exact ⟨Classical.arbitrary _,fun m => (z m).elim⟩
  choose y hy using h
  exact ⟨y,e.mono hy⟩

theorem onto (u : Ultrafilter T) : Surjective (Germ.coeRingHom (R := K) (u : Filter T)) :=
  fun x => Germ.inductionOn x fun a => ⟨a,rfl⟩

open Polynomial in
theorem closed [IsAlgClosed K] : IsAlgClosed Ω := by
  apply IsAlgClosed.of_exists_root
  intro p mon irr
  have deg := irr.natDegree_pos
  let n := p.natDegree
  have c : p.coeff n ≠ 0 := mon.coeff_natDegree ▸ one_ne_zero
  obtain ⟨q,eq⟩ := Polynomial.map_surjective π₀ (onto u) p
  have e : π₀ (q.coeff n) ≠ 0 := by rwa [← coeff_map,eq]
  have ne : ∀ᶠ t in (u : Filter T), q.coeff n t ≠ 0 :=
    (u.em (fun t => q.coeff n t = 0)).resolve_left fun z => e (Germ.coe_eq.mpr z)
  have r : ∀ᶠ t in (u : Filter T), ∃ x, eval x (q.map (Pi.evalRingHom (fun _ : T => K) t)) = 0 := by
    filter_upwards [ne] with t h
    apply IsAlgClosed.exists_root
    intro d
    apply h
    have z := coeff_eq_zero_of_natDegree_lt (p := q.map (Pi.evalRingHom (fun _ : T => K) t)) (n := n)
      ((natDegree_le_of_degree_le (n := 0) (by simpa using d.le)).trans_lt deg)
    rwa [coeff_map] at z
  obtain ⟨x,hx⟩ := choose_eventually r
  refine ⟨π₀ x,?_⟩
  rw [← eq,eval_map_apply]
  apply Germ.coe_eq.mpr
  filter_upwards [hx] with t ht
  exact (eval_map_apply (p := q) (Pi.evalRingHom (fun _ : T => K) t) x).symm.trans ht

def limVec (u : Ultrafilter T) (v : T → I → K) : I → Germ (u : Filter T) K :=
  fun i => Germ.coeRingHom (u : Filter T) (fun t => v t i)

variable [Finite I]

omit [Finite I] in
theorem limVec_onto (u : Ultrafilter T) :
    Surjective (limVec (I := I) (K := K) u) := by
  intro v
  choose x hx using fun i => onto u (v i)
  exact ⟨fun t i => x i t,funext hx⟩

theorem limVec_eq {v w : T → I → K} :
    limVec u v = limVec u w ↔ ∀ᶠ t in (u : Filter T), v t = w t := by
  rw [funext_iff]
  simp only [limVec,Germ.coe_coeRingHom,Germ.coe_eq,EventuallyEq,funext_iff,eventually_all]

def limit (u : Ultrafilter T) (U : T → Submodule K (I → K)) :
    Submodule (Germ (u : Filter T) K) (I → Germ (u : Filter T) K) where
  carrier := {v | ∃ w, (∀ᶠ t in (u : Filter T), w t ∈ U t) ∧ limVec u w = v}
  zero_mem' := ⟨0,.of_forall fun t => (U t).zero_mem,rfl⟩
  add_mem' := by
    rintro _ _ ⟨x,a,rfl⟩ ⟨y,b,rfl⟩
    exact ⟨x + y,(a.and b).mono fun t h => (U t).add_mem h.1 h.2,rfl⟩
  smul_mem' := by
    rintro c _ ⟨x,m,rfl⟩
    obtain ⟨a,rfl⟩ := onto u c
    exact ⟨fun t => a t • x t,m.mono fun t h => (U t).smul_mem _ h,rfl⟩

theorem mem_limit {U : T → Submodule K (I → K)} {v : T → I → K} :
    limVec u v ∈ limit u U ↔ ∀ᶠ t in (u : Filter T), v t ∈ U t := by
  constructor
  · rintro ⟨w,a,b⟩
    exact (a.and (limVec_eq.mp b)).mono fun _ h => h.2 ▸ h.1
  exact fun m => ⟨_,m,rfl⟩

omit [Finite I] in
theorem lim_sum {J : Type} [Fintype J] {x : T → J → K} :
    π₀ (fun t => ∑ i, x t i) = ∑ i, π₀ (fun t => x t i) := by
  rw [← map_sum]
  exact congrArg π₀ (funext fun t => (Finset.sum_apply t Finset.univ (fun j t => x t j)).symm)

def lift (h : T → K →+* K) : Ω →+* Ω where
  toFun := Germ.map' (fun f t => h t (f t))
    (fun _ _ z => z.mono fun t ht => congrArg (h t) ht)
  map_one' := Germ.coe_eq.mpr (.of_forall fun t => map_one (h t))
  map_zero' := Germ.coe_eq.mpr (.of_forall fun t => map_zero (h t))
  map_add' a b := Germ.inductionOn₂ a b fun x y =>
    Germ.coe_eq.mpr (.of_forall fun t => map_add (h t) (x t) (y t))
  map_mul' a b := Germ.inductionOn₂ a b fun x y =>
    Germ.coe_eq.mpr (.of_forall fun t => map_mul (h t) (x t) (y t))

theorem lift_apply (h : T → K →+* K) (x : T → K) :
    lift (u := u) h (π₀ x) = π₀ (fun t => h t (x t)) := rfl

theorem eventually_preserves {U : T → Submodule K (I → K)} {h : T → K →+* K}
    (m : Preserves (limit u U) (lift h)) :
    ∀ᶠ t in (u : Filter T), Preserves (U t) (h t) := by
  refine (u.em _).resolve_right fun b => ?_
  simp only [Preserves,not_forall,exists_prop] at b
  obtain ⟨x,hx⟩ := choose_eventually b
  have z : ∀ᶠ t in (u : Filter T), (fun i => h t (x t i)) ∈ U t :=
    mem_limit.mp (m _ (mem_limit.mpr (hx.mono fun _ e => e.1)))
  obtain ⟨t,⟨⟨_,no⟩,y⟩⟩ := (hx.and z).exists
  exact no y

end CatLib.Frobenius.External.Companion.Evaluation
