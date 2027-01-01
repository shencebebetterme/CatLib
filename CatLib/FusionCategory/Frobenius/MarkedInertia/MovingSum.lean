/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:50:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.SeparateLifts

/-! # The coordinate sum does not affect the conjugacy class of a turn
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000

open CatLib.PlaneConfiguration PathGeometry Travel Topology
open Shrinking Filter
open scoped unitInterval
variable {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))} {Q : Type} [Group Q]
    {m : ℕ} {V : ValuationSubring ℂ} {k : Type} [Field k]
    {j : k →+* IsLocalRing.ResidueField V}
    {A : Set (Fin n)} {a : Ordered n} {u : Punctured}
    {v : Fin n → k} {s : k}
variable (hn : 0 < n) {T : Reading (Colored H) Q}

def withSum (p : Path a a) (d : Path u u) : Path (normalize hn a u) (normalize hn a u) where
  toFun t := normalize hn (p t) (d t)
  continuous_toFun := continuous_normalize hn p.continuous d.continuous
  source' := by rw [p.source,d.source]
  target' := by rw [p.target,d.target]

abbrev sumWalk (T : Reading (Colored H) Q) (p : Path a a) (d : Path u u) :=
  walk T ((withSum hn p d).map (forget H).continuous)

theorem sumWalk_split (T : Reading (Colored H) Q) (p : Path a a) (d : Path u u) :
    sumWalk hn T p d =
      sumWalk hn T p (Path.refl u) * sumWalk hn T (Path.refl a) d := by
  have F : Fills (withSum hn p (Path.refl u)) (withSum hn (Path.refl a) d)
      (Path.refl _) (withSum hn p d) := by
    let f : C(I × I,Space n) := ⟨fun t => normalize hn (p t.1) (d (t.1*t.2)),
      continuous_normalize hn (p.continuous.comp continuous_fst)
        (d.continuous.comp (continuous_fst.mul continuous_snd))⟩
    refine ⟨f,fun t => ?_,fun t => ?_,fun t => ?_,fun t => ?_⟩
    · change normalize hn (p t) (d (t*0)) = _
      rw [mul_zero,d.source]
      rfl
    · change normalize hn (p 1) (d (1*t)) = _
      rw [one_mul,p.target]
      rfl
    · change normalize hn (p 0) (d (0*t)) = _
      rw [zero_mul,p.source,d.source]
      rfl
    change normalize hn (p t) (d (t*1)) = _
    rw [mul_one]
    rfl
  have e := square T (F.map (forget H))
  rw [show (Path.refl (normalize hn a u)).map (forget H).continuous = Path.refl _ from rfl,walk_refl,one_mul] at e
  exact e.symm

theorem sumWalk_transport {b : Ordered n} {v : Punctured}
    {p : Path a a} {q : Path b b} {d : Path u u} {e : Path v v}
    {r : Path a b} {s : Path u v} (f : Fills r q p r) (g : Fills s e d s) :
    IsConj (sumWalk hn T q e) (sumWalk hn T p d) := by
  obtain ⟨m,a0,a1,b0,b1⟩ := f
  obtain ⟨l,x0,x1,y0,y1⟩ := g
  let h : Path (normalize hn a u) (normalize hn b v) :=
    ⟨⟨fun t => normalize hn (r t) (s t),continuous_normalize hn r.continuous s.continuous⟩,
      by simp,by simp⟩
  have F : Fills h (withSum hn q e) (withSum hn p d) h := by
    refine ⟨⟨fun t => normalize hn (m t) (l t),continuous_normalize hn m.continuous l.continuous⟩,
      fun t => ?_,fun t => ?_,fun t => ?_,fun t => ?_⟩
    all_goals simp only [ContinuousMap.coe_mk,a0,a1,b0,b1,x0,x1,y0,y1]; rfl
  exact isConj_iff.mpr ⟨_,mul_inv_eq_of_eq_mul (square T (F.map (forget H)))⟩

theorem stationary {X : Type} [TopologicalSpace X] {x y : X} (p : Path x y) :
    Fills p (Path.refl y) (Path.refl x) p :=
  ⟨⟨fun t => p t.1,by fun_prop⟩,fun _ => rfl,fun _ => p.target,fun _ => p.source,fun _ => rfl⟩


theorem vertical_shrinks (good : Good V a) (d : Path u u) :
    Shrinks V (onlySum n) (withSum hn (Path.refl a) d) := by
  let w (t) := (d t).val
  have nw (t) : w t ≠ 0 := (d t).2
  have hw : Continuous w := d.continuous.subtype_val
  let s := fun r t => (⟨radial w r t,radial_ne nw r t⟩ : Punctured)
  let F := fun r t => normalize hn a (s r t)
  apply contract F
  · exact continuous_normalize hn continuous_const
      ((Complex.continuous_ofReal.comp continuous_fst.subtype_val).mul
        (hw.comp continuous_snd) |>.subtype_mk _)
  · intro r
    exact congrArg (normalize hn a) (show s r 1 = s r 0 by
      apply Subtype.ext
      change _ * (d 1).val = _ * (d 0).val
      rw [d.source,d.target])
  · intro t
    exact congrArg (normalize hn a) (show s initial t = d t from
      Subtype.ext (by change ((1:ℝ):ℂ) * w t = w t; simp))
  refine ⟨fun j => radial w (radius j),fun j => radial_ne nw _,radial_limit hw,?_⟩
  rintro (_|(_|b))
  · refine ⟨1,one_ne_zero,V.one_mem,by simp,fun t => ?_⟩
    simp [form,onlySum]
  · refine ⟨1,one_ne_zero,V.one_mem,by simp,fun t => ?_⟩
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun j => by
      simp only [form,onlySum,mem_singleton_iff,ite_true]
      change 1 = (∑ i, (shift a (s (radius j) (t j)).val).val i) / _
      rw [shift_sum hn]
      exact (div_self (radial_ne nw _ _)).symm)
  obtain ⟨nz,u,v⟩ := good.diff _ _ b.2
  refine ⟨_,nz,u,v,fun t => ?_⟩
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun j => by
    simp only [form,onlySum,mem_singleton_iff,Option.some.injEq,reduceCtorEq,ite_false,div_one]
    exact (shift_diff a (s (radius j) (t j)).val _ _).symm)


theorem stationary_loop {X : Type} [TopologicalSpace X] {x : X} (p : Path x x) :
    Fills (Path.refl x) p p (Path.refl x) :=
  ⟨⟨fun t => p t.2,by fun_prop⟩,fun _ => p.source,fun _ => rfl,fun _ => rfl,fun _ => p.target⟩

theorem Bounds.sum_conjugate {b : Ordered n} (B : Bounds V H m T) (good : Good V b)
    (p : Path a a) (d : Path u u) :
    IsConj (sumWalk hn T p d) (sumWalk hn T p (Path.refl unit)) := by
  have := PlaneConfiguration.pathConnectedSpace n
  let r := PathConnectedSpace.somePath a b
  have : PathConnectedSpace Punctured := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) (0 : ℂ))
  let s := PathConnectedSpace.somePath unit u
  have kill : sumWalk hn T (Path.refl b) d = 1 :=
    B.translation _ (vertical_shrinks hn good d)
  have tr := sumWalk_transport hn (T := T) (stationary r) (stationary_loop d)
  obtain ⟨z,e⟩ := isConj_iff.mp tr
  rw [kill,mul_one,mul_inv_cancel] at e
  rw [sumWalk_split,← e,mul_one]
  exact sumWalk_transport hn (stationary_loop p) (stationary s)

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
