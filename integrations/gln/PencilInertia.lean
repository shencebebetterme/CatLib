/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:33:55 +08:00
-/
import integrations.gln.PencilCover
import Lean.Util.CollectAxioms

/-! # Finite inertia on every sheet above zero -/

noncomputable section
namespace CatLib.Frobenius.Gln.Pencils
open Function Set Filter Topology PadicSections PadicSections.GrothendieckTeichmullerTheory
open CatLib.Frobenius.Pencil
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {n : ℕ}

open Polynomial
open GaloisActionOnCovers

theorem circle {ε : ℝ} (e : 0 < ε) {b : A} {γ δ : Path b b} (st : Std b γ δ) :
    ∃ (u : A) (d : Path u u), (∀ t, ‖(d t).val‖ < ε) ∧
      ∃ p ∈ P u b, cls γ = p * cls d * p⁻¹ := by
  obtain ⟨r,hr,h⟩ := exists_between (lt_min e zero_lt_one)
  obtain ⟨re,ho⟩ := lt_min_iff.mp h
  have rn : ‖(r : ℂ)‖ = r := by simp [abs_of_pos hr]
  have avoid (s : ℂ) (m : s ∈ range a01.val) : ‖s‖ ≠ ‖(r : ℂ)‖ := by
    rcases (inside s).mp m with rfl|rfl
    · rw [norm_zero,rn]
      exact hr.ne
    rw [norm_one,rn]
    exact ho.ne'
  let u : A := ⟨r,fun m => avoid _ m rfl⟩
  let d : Path u u := CircleLoopThrough (S := range a01.val) u avoid
  have nd (t) : ‖(d t).val‖ = r := by
    change ‖GaloisActionOnCovers.ex t * (r : ℂ)‖ = r
    rw [norm_mul,norm_circleExp,one_mul,rn]
  refine ⟨u,d,fun t => (nd t).trans_lt re,?_⟩
  have : PathConnectedSpace A := (fibr.completionFactA _ |>.2.2.2.2 a01).1
  obtain ⟨q⟩ := PathConnectedSpace.joined u b
  have small_cusp : IsCuspLoop a01 0 b (cls q * cls d * (cls q)⁻¹) := by
    refine ⟨u,d,?_,?_,cls q,cls_mem _,rfl⟩
    · intro i hi
      fin_cases i
      · exact (hi rfl).elim
      change ‖(r : ℂ) - 0‖ < ‖(1 : ℂ) - 0‖
      rwa [sub_zero,sub_zero,rn,norm_one]
    intro t
    change _ = 0 + _ * (u.val - 0)
    rw [zero_add,sub_zero]
    rfl
  have big_cusp : IsCuspLoop a01 0 b (cls γ) := by
    refine ⟨b,γ,?_,?_,1,P.one _,by simp⟩
    · intro i hi
      fin_cases i
      · exact (hi rfl).elim
      change ‖b.val - 0‖ < ‖(1 : ℂ) - 0‖
      rw [st.1]
      norm_num
    intro t
    change _ = 0 + _ * (b.val - 0)
    rw [(st.2 t).1,st.1]
    ring
  obtain ⟨x,_,cx⟩ := (cusp _ |>.2 a01 b).1 0
  obtain ⟨a,ha,eq⟩ := (cx _).mp small_cusp
  obtain ⟨c,hc,eq'⟩ := (cx _).mp big_cusp
  refine ⟨_,P.mul (P.mul (mem_Pi.mp hc) (P.inv (mem_Pi.mp ha))) (cls_mem q),?_⟩
  rw [eq']
  calc
    _ = c * a⁻¹ * (a * x * a⁻¹) * (c * a⁻¹)⁻¹ := by group
    _ = _ := by rw [← eq]; group

theorem repeat_circle {ε : ℝ} {b : A} (d : Path b b) (h : ∀ t, ‖(d t).val‖ < ε) (k : ℕ) :
    ∃ d' : Path b b, cls d' = cls d ^ k ∧ ∀ t, ‖(d' t).val‖ < ε := by
  induction k with
  | zero =>
    refine ⟨.refl b,by rw [pow_zero,cls_refl],fun _ => ?_⟩
    simpa using h 0
  | succ k ih =>
    obtain ⟨d',e,u⟩ := ih
    refine ⟨d.trans d',by rw [cls_trans,e,pow_succ],?_⟩
    intro t
    rw [Path.trans_apply]
    split
    · exact h _
    exact u _

theorem lift_path {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    (f : C(X,Z)) (c : IsCoveringMap f) (fin : ∀ z, (f ⁻¹' {z}).Finite)
    {x : X} {z : Z} (a : f x = z) (d : Path z z) {g : G X} (p : g ∈ P x x)
    (e : profinitePathMap f g = cls d) :
    ∃ l : Path x x, g = cls l ∧ ∀ t, f (l t) = d t := by
  subst z
  let b := c.liftPath d x d.source
  have lift (t) : f (b t) = d t := congrFun (c.liftPath_lifts d x d.source) t
  let l : Path x (b 1) := ⟨b,c.liftPath_zero _ _ _,rfl⟩
  have eq : (x,g) = (b 1,cls l) := by
    apply (T.covering_of_all P1.p1_all _ _ f c fin x (f x) _ (cls_mem d)).unique
    · exact ⟨rfl,p,e⟩
    refine ⟨(lift _).trans d.target,cls_mem l,?_⟩
    rw [gmap_cls_eq_cls_map]
    exact cls_congr _ _ lift
  refine ⟨l.cast rfl (congrArg Prod.fst eq),?_,lift⟩
  rw [cls_cast]
  exact congrArg Prod.snd eq

variable (H : Cover n)

theorem small_trivial : ∃ ε > (0 : ℝ), ∀ (x : Y H) (l : Path x x),
    (∀ t, ‖(cover H (l t)).val‖ < ε) → profinitePathMap (front H) (cls l) = 1 := by
  have safe : ∀ z ∈ range (cuts n).val, (extPoly ℂ H.poly).eval z ≠ 0 := by
    rintro _ ⟨u,rfl⟩
    exact (H.cuts u).trans_ne one_ne_zero
  obtain ⟨ε,hε,k⟩ := small (finite_range _).isClosed _ (H.nonzero ℂ) safe
  refine ⟨ε,hε,?_⟩
  intro x l h
  let p (t : unitInterval) := (l t).val
  obtain ⟨z,r,sub,ball⟩ := k (range p) (range_nonempty _)
    (isPreconnected_range (continuous_subtype_val.comp l.continuous))
    (by rintro _ ⟨t,rfl⟩; exact h t)
  have eq : discretePathClass (l.map (forget H).continuous) = 1 :=
    topo.convex_holds ℂ _ _ (convex_ball z r) (fun _ hz => ball hz) _ _
      (by rintro _ ⟨t,rfl⟩; exact sub (mem_range_self t))
  rw [front,profinitePathMap_comp,gmap_cls_eq_cls_map,cls,eq,map_one,map_one]

theorem unmarked {b : A} {γ δ : Path b b} (st : Std b γ δ)
    {y : Y H} {g : G (Y H)} (gy : g ∈ P y y)
    {p : G A} (hp : p ∈ P b (cover H y)) (k : ℕ)
    (e : profinitePathMap (cover H) g = p * cls γ ^ k * p⁻¹) :
    profinitePathMap (front H) g = 1 := by
  obtain ⟨ε,he,kill⟩ := small_trivial H
  obtain ⟨u,d,hd,s,hs,a⟩ := circle he st
  obtain ⟨d',ea,hd'⟩ := repeat_circle d hd k
  obtain ⟨⟨x,q⟩,hx,hq,eq⟩ := (T.covering_of_all P1.p1_all _ _ (cover H) (covering H)
    (finite_fibre H) y u _ (P.inv (P.mul hp hs))).exists
  change profinitePathMap (cover H) q = (p * s)⁻¹ at eq
  have qg := P.mul (P.mul hq gy) (P.inv hq)
  have e' : profinitePathMap (cover H) (q * g * q⁻¹) = cls d' := by
    rw [map_mul,map_mul,map_inv,eq,e,a,ea,conj_pow]
    group
  obtain ⟨l,hl,ep⟩ := lift_path (cover H) (covering H) (finite_fibre H) hx d' qg e'
  have t := kill x l fun i => by rw [ep]; exact hd' i
  rw [← hl,map_mul,map_mul,map_inv] at t
  apply mul_left_cancel (a := profinitePathMap (front H) q)
  rw [mul_one]
  exact (mul_inv_eq_one.mp t)

open Lean in
run_cmd do
  for name in [``unmarked] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Pencils
