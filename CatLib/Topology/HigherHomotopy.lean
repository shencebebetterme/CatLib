/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/HomotopyGroup/Basic.
-/
module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homotopy.Affine
public import Mathlib.Topology.Homotopy.Product

@[expose] public section

namespace CatLib

/-! # Triviality of higher homotopy groups

The boundary of a cube of dimension at least two is connected, so any lift of
a based generalized loop through a covering is again a based generalized loop.
Moving the basepoint along a path preserves triviality.
-/

open scoped unitInterval Topology Topology.Homotopy

/-- Reduce a statement about a fundamental group element to a statement about a path. -/
@[elab_as_elim] theorem loop_induction {X : Type*} [TopologicalSpace X] {x : X}
    {P : FundamentalGroup X x → Prop} (a : FundamentalGroup X x)
    (mk : ∀ p : Path x x, P (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) :
    P a := by
  obtain ⟨p,hp⟩ : ∃ p, Path.Homotopic.Quotient.mk p = FundamentalGroup.toPath a :=
    Quotient.exists_rep _
  exact (show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = a from
    CategoryTheory.End.ext hp) ▸ mk p

namespace Cube

variable (N : Type*)

/-- The unit interval is contractible. -/
theorem contractibleSpace_unitInterval : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩

/-- The unit interval is locally path-connected. -/
theorem locallyPathConnectedSpace_unitInterval : LocallyPathConnectedSpace I :=
  (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace

/-- The cube `N → I` is contractible. -/
theorem contractibleSpace : ContractibleSpace (N → I) := by
  refine (contractible_iff_id_nullhomotopic _).2 ⟨fun _ => 0, ⟨?_⟩⟩
  refine
    { toFun := fun p i => ⟨(1 - (p.1 : ℝ)) * (p.2 i : ℝ), ?_⟩
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_ }
  · exact ⟨mul_nonneg (sub_nonneg.2 p.1.2.2) (p.2 i).2.1,
      (mul_le_of_le_one_left (p.2 i).2.1 (sub_le_self _ p.1.2.1)).trans (p.2 i).2.2⟩
  · refine continuous_pi fun i => Continuous.subtype_mk ?_ _
    fun_prop
  · intro y
    funext i
    apply Subtype.ext
    simp
  · intro y
    funext i
    apply Subtype.ext
    simp

/-- The cube `N → I` is simply connected. -/
theorem simplyConnectedSpace : SimplyConnectedSpace (N → I) :=
  haveI := contractibleSpace N
  inferInstance

/-- The cube `N → I` is preconnected. -/
theorem preconnectedSpace : PreconnectedSpace (N → I) :=
  haveI := contractibleSpace N
  inferInstance

/-- The cube `N → I` is locally path-connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace (N → I) :=
  haveI := locallyPathConnectedSpace_unitInterval
  haveI := contractibleSpace_unitInterval
  inferInstance

variable {N}

/-- The face `{y | y i = c}` of the cube is connected. -/
theorem isPreconnected_face [DecidableEq N] (i : N) (c : I) :
    IsPreconnected {y : N → I | y i = c} := by
  have h : {y : N → I | y i = c} = (fun y : N → I => Function.update y i c) '' Set.univ := by
    ext y
    constructor
    · intro hy
      refine ⟨y, Set.mem_univ _, ?_⟩
      rw [← show y i = c from hy]
      exact Function.update_eq_self i y
    · rintro ⟨z, -, rfl⟩
      simp
  rw [h]
  have := contractibleSpace N
  exact isPreconnected_univ.image _ (continuous_id.update i continuous_const).continuousOn

/-- The boundary of the cube `N → I` is connected as soon as `N` has two distinct elements:
all the faces `{y | y i = 0}` contain the zero vertex, and each face `{y | y i = 1}` meets a
face `{y | y j = 0}` with `j ≠ i`. -/
theorem isPreconnected_boundary [Nontrivial N] : IsPreconnected (Cube.boundary N) := by
  classical
  have h0 : IsPreconnected (⋃ j : N, {y : N → I | y j = 0}) :=
    isPreconnected_iUnion ⟨fun _ => 0, Set.mem_iInter.2 fun j => rfl⟩
      fun j => isPreconnected_face j 0
  have h1 : ∀ i : N, IsPreconnected ({y : N → I | y i = 1} ∪ ⋃ j : N, {y : N → I | y j = 0}) := by
    intro i
    obtain ⟨j, hj⟩ := exists_ne i
    refine (isPreconnected_face i 1).union' ?_ h0
    refine ⟨Function.update (fun _ => 0) i 1, by simp, Set.mem_iUnion.2 ⟨j, ?_⟩⟩
    simp [Function.update_of_ne hj]
  have h : Cube.boundary N =
      ⋃ i : N, ({y : N → I | y i = 1} ∪ ⋃ j : N, {y : N → I | y j = 0}) := by
    ext y
    simp only [Cube.boundary, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i, hi | hi⟩
      · exact ⟨i, Or.inr ⟨i, hi⟩⟩
      · exact ⟨i, Or.inl hi⟩
    · rintro ⟨i, hi | ⟨j, hj⟩⟩
      · exact ⟨i, Or.inr hi⟩
      · exact ⟨j, Or.inl hj⟩
  rw [h]
  exact isPreconnected_iUnion
    ⟨fun _ => 0, Set.mem_iInter.2 fun i => Or.inr (Set.mem_iUnion.2 ⟨i, rfl⟩)⟩ h1

/-- The zero vertex lies on the boundary of a cube of positive dimension. -/
theorem zero_mem_boundary [Nonempty N] : (fun _ => 0 : N → I) ∈ Cube.boundary N :=
  ⟨Classical.arbitrary N, Or.inl rfl⟩


/-- Rescaling of the cube about its centre by the factor `1 + s`, followed by the retraction of
each coordinate to the unit interval. -/
noncomputable def scale (s : ℝ) (t : I^N) : I^N := fun i =>
  Set.projIcc (0 : ℝ) 1 zero_le_one ((1 + s) * (t i : ℝ) - s / 2)

theorem continuous_scale : Continuous fun q : ℝ × (I^N) => scale q.1 q.2 := by
  refine continuous_pi fun i => continuous_projIcc.comp ?_
  fun_prop

theorem scale_zero (t : I^N) : scale 0 t = t := by
  funext i
  simp [scale]

variable [Fintype N]

/-- The distance from the centre of the cube in the supremum norm, normalised to be `1` on the
boundary: the supremum of `|2 t i - 1|`. -/
noncomputable def rad (t : I^N) : ℝ := ‖fun i => 2 * (t i : ℝ) - 1‖

theorem continuous_rad : Continuous (rad : (I^N) → ℝ) := by
  unfold rad
  fun_prop

theorem rad_nonneg (t : I^N) : 0 ≤ rad t := norm_nonneg _

theorem abs_le_rad (t : I^N) (i : N) : |2 * (t i : ℝ) - 1| ≤ rad t :=
  norm_le_pi_norm (fun i => 2 * (t i : ℝ) - 1) i

theorem rad_le_one (t : I^N) : rad t ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [(t i).2.1, (t i).2.2]

theorem rad_eq_one_of_mem_boundary {t : I^N} (ht : t ∈ Cube.boundary N) : rad t = 1 := by
  refine le_antisymm (rad_le_one t) ?_
  obtain ⟨i, hi | hi⟩ := ht
  · have := abs_le_rad t i
    rw [hi] at this
    simpa using this
  · have := abs_le_rad t i
    rw [hi] at this
    norm_num at this
    exact this

/-- A point at distance at least `1 / (1 + s)` from the centre is pushed to the boundary by the
rescaling with factor `1 + s`. -/
theorem scale_mem_boundary {s : ℝ} (hs : 0 ≤ s) {t : I^N} (ht : 1 ≤ (1 + s) * rad t) :
    scale s t ∈ Cube.boundary N := by
  have hs1 : 0 < 1 + s := by linarith
  have hex : ∃ i, 1 ≤ (1 + s) * |2 * (t i : ℝ) - 1| := by
    by_contra hcon
    push Not at hcon
    have h1 : rad t < 1 / (1 + s) := by
      refine (pi_norm_lt_iff (by positivity)).2 fun i => ?_
      rw [Real.norm_eq_abs, lt_div_iff₀ hs1, mul_comm]
      exact hcon i
    rw [lt_div_iff₀ hs1, mul_comm] at h1
    linarith
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, ?_⟩
  rcases le_total 0 (2 * (t i : ℝ) - 1) with h | h
  · right
    rw [abs_of_nonneg h] at hi
    exact Set.projIcc_of_right_le _ (by nlinarith)
  · left
    rw [abs_of_nonpos h] at hi
    exact Set.projIcc_of_le_left _ (by nlinarith)

theorem scale_mem_boundary_of_mem {s : ℝ} (hs : 0 ≤ s) {t : I^N} (ht : t ∈ Cube.boundary N) :
    scale s t ∈ Cube.boundary N :=
  scale_mem_boundary hs (by rw [rad_eq_one_of_mem_boundary ht]; linarith)

end Cube

variable {N : Type*} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

namespace GenLoop
open _root_.GenLoop
section Fintype

variable [Fintype N] [Nonempty N]

/-- A generalized loop that is freely null-homotopic through maps that are constant on the
boundary of the cube is null-homotopic relative to the boundary. -/
theorem homotopic_const_of_homotopy {x c : X} (f : Ω^ N X x)
    (K : ContinuousMap.Homotopy f.1 (ContinuousMap.const _ c))
    (hK : ∀ s, ∀ t ∈ Cube.boundary N, ∀ t' ∈ Cube.boundary N, K (s, t) = K (s, t')) :
    Homotopic f const := by
  -- the zero vertex, a point of the boundary
  have h0 : (fun _ => 0 : I^N) ∈ Cube.boundary N := Cube.zero_mem_boundary
  have hp0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : I) := Set.projIcc_left _
  -- the depth function: `0` on the boundary, `1` on the inner half of the cube
  let δ : (I^N) → I := fun t => Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (1 - Cube.rad t))
  have hδc : Continuous δ := by
    have := Cube.continuous_rad (N := N)
    exact continuous_projIcc.comp (by fun_prop)
  have hδ0 : ∀ t ∈ Cube.boundary N, δ t = 0 := by
    intro t ht
    exact Set.projIcc_of_le_left _ (by rw [Cube.rad_eq_one_of_mem_boundary ht]; norm_num)
  have hδ1 : ∀ t, Cube.scale 1 t ∉ Cube.boundary N → δ t = 1 := by
    intro t ht
    have h1 : ¬ (1 ≤ (1 + 1) * Cube.rad t) := fun h => ht (Cube.scale_mem_boundary zero_le_one h)
    exact Set.projIcc_of_right_le _ (by linarith)
  -- the path traced by the boundary
  let g : C(I^N, X) := ⟨fun t => K (δ t, fun _ => 0), by fun_prop⟩
  have hgx : ∀ t ∈ Cube.boundary N, g t = x := by
    intro t ht
    change K (δ t, fun _ => 0) = x
    rw [hδ0 t ht, K.apply_zero]
    exact f.2 _ h0
  -- first homotopy: from `f` to `g`
  have H₁ : f.1.HomotopicRel g (Cube.boundary N) := by
    refine ⟨⟨⟨⟨fun q => K (Set.projIcc (0 : ℝ) 1 zero_le_one ((q.1 : ℝ) * (δ q.2 : ℝ)),
      Cube.scale (q.1 : ℝ) q.2), ?_⟩, ?_, ?_⟩, ?_⟩⟩
    · refine K.continuous.comp (Continuous.prodMk (continuous_projIcc.comp ?_) ?_)
      · exact (continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp (hδc.comp continuous_snd))
      · exact Cube.continuous_scale.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    · intro t
      change K (Set.projIcc (0 : ℝ) 1 zero_le_one (((0 : I) : ℝ) * (δ t : ℝ)),
        Cube.scale ((0 : I) : ℝ) t) = f.1 t
      rw [Set.Icc.coe_zero, zero_mul, hp0, Cube.scale_zero]
      exact K.apply_zero t
    · intro t
      change K (Set.projIcc (0 : ℝ) 1 zero_le_one (((1 : I) : ℝ) * (δ t : ℝ)),
        Cube.scale ((1 : I) : ℝ) t) = K (δ t, fun _ => 0)
      rw [Set.Icc.coe_one, one_mul, Set.projIcc_val]
      by_cases hb : Cube.scale 1 t ∈ Cube.boundary N
      · exact hK _ _ hb _ h0
      · rw [hδ1 t hb, K.apply_one, K.apply_one]
        rfl
    · intro s t ht
      change K (Set.projIcc (0 : ℝ) 1 zero_le_one ((s : ℝ) * (δ t : ℝ)),
        Cube.scale (s : ℝ) t) = f.1 t
      rw [hδ0 t ht, Set.Icc.coe_zero, mul_zero, hp0, K.apply_zero]
      exact (f.2 _ (Cube.scale_mem_boundary_of_mem s.2.1 ht)).trans (f.2 _ ht).symm
  -- second homotopy: from `g` to the constant loop
  have H₂ : g.HomotopicRel (const : Ω^ N X x).1 (Cube.boundary N) := by
    refine ⟨⟨⟨⟨fun q => K (Set.projIcc (0 : ℝ) 1 zero_le_one ((1 - (q.1 : ℝ)) * (δ q.2 : ℝ)),
      fun _ => 0), ?_⟩, ?_, ?_⟩, ?_⟩⟩
    · refine K.continuous.comp (Continuous.prodMk (continuous_projIcc.comp ?_) continuous_const)
      exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp (hδc.comp continuous_snd))
    · intro t
      change K (Set.projIcc (0 : ℝ) 1 zero_le_one ((1 - ((0 : I) : ℝ)) * (δ t : ℝ)),
        fun _ => 0) = K (δ t, fun _ => 0)
      rw [Set.Icc.coe_zero, sub_zero, one_mul, Set.projIcc_val]
    · intro t
      change K (Set.projIcc (0 : ℝ) 1 zero_le_one ((1 - ((1 : I) : ℝ)) * (δ t : ℝ)),
        fun _ => 0) = x
      rw [Set.Icc.coe_one, sub_self, zero_mul, hp0, K.apply_zero]
      exact f.2 _ h0
    · intro s t ht
      change K (Set.projIcc (0 : ℝ) 1 zero_le_one ((1 - (s : ℝ)) * (δ t : ℝ)),
        fun _ => 0) = g t
      rw [hgx t ht, hδ0 t ht, Set.Icc.coe_zero, mul_zero, hp0, K.apply_zero]
      exact f.2 _ h0
  exact H₁.trans H₂

end Fintype

end GenLoop

namespace HomotopyGroup

/-- The homotopy group `HomotopyGroup N X x` is trivial if and only if every generalized loop at
`x` is homotopic, relative to the boundary of the cube, to the constant one. -/
theorem subsingleton_iff {x : X} :
    Subsingleton (HomotopyGroup N X x) ↔
      ∀ g : Ω^ N X x, GenLoop.Homotopic g GenLoop.const := by
  constructor
  · intro h g
    exact Quotient.exact (@Subsingleton.elim _ h (Quotient.mk (GenLoop.Homotopic.setoid N x) g)
      (Quotient.mk (GenLoop.Homotopic.setoid N x) GenLoop.const))
  · intro h
    refine ⟨fun a b => ?_⟩
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b => exact Quotient.sound ((h a).trans (h b).symm)


/-- Triviality of a homotopy group of positive dimension does not depend on the base point
within a path component: a generalized loop at `y` is dragged along a path to a generalized loop
at `x`, and a null-homotopy of the latter gives a free null-homotopy of the former through maps
that are constant on the boundary of the cube. -/
theorem subsingleton_of_joined [Fintype N] [Nonempty N] {x y : X} (h : Joined x y)
    (hx : Subsingleton (HomotopyGroup N X x)) : Subsingleton (HomotopyGroup N X y) := by
  rw [subsingleton_iff] at hx ⊢
  intro f
  obtain ⟨α⟩ := h
  let d : (I^N) → ℝ := fun t => 2 * (1 - Cube.rad t)
  have hdc : Continuous d := by
    have := Cube.continuous_rad (N := N)
    fun_prop
  have hd0 : ∀ t ∈ Cube.boundary N, d t = 0 := by
    intro t ht
    change 2 * (1 - Cube.rad t) = 0
    rw [Cube.rad_eq_one_of_mem_boundary ht]
    norm_num
  have hdnn : ∀ t, 0 ≤ d t := fun t => by
    change 0 ≤ 2 * (1 - Cube.rad t)
    linarith [Cube.rad_le_one t]
  -- the dragging map: at time `u` the boundary of the cube sits at `α u`
  let G : I × (I^N) → X := fun q =>
    if d q.2 ≤ 1 - (q.1 : ℝ) then α.extend ((q.1 : ℝ) + d q.2)
    else f (Cube.scale (1 - (q.1 : ℝ)) q.2)
  have hG : Continuous G := by
    refine Continuous.if_le ?_ ?_ (hdc.comp continuous_snd)
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)) ?_
    · exact α.continuous_extend.comp
        ((continuous_subtype_val.comp continuous_fst).add (hdc.comp continuous_snd))
    · exact f.1.continuous.comp (Cube.continuous_scale.comp
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk
          continuous_snd))
    · intro q hq
      have hq' : 2 * (1 - Cube.rad q.2) = 1 - (q.1 : ℝ) := hq
      have h1 : (q.1 : ℝ) + d q.2 = 1 := by
        change (q.1 : ℝ) + 2 * (1 - Cube.rad q.2) = 1
        linarith
      have h2 : Cube.scale (1 - (q.1 : ℝ)) q.2 ∈ Cube.boundary N := by
        refine Cube.scale_mem_boundary (by linarith [q.1.2.2]) ?_
        nlinarith [q.1.2.1, q.1.2.2]
      rw [h1, Path.extend_one]
      exact (f.2 _ h2).symm
  have hGb : ∀ (u : I) (t : I^N), t ∈ Cube.boundary N → G (u, t) = α.extend (u : ℝ) := by
    intro u t ht
    have : d t ≤ 1 - (u : ℝ) := by rw [hd0 t ht]; linarith [u.2.2]
    change (if d t ≤ 1 - (u : ℝ) then α.extend ((u : ℝ) + d t)
      else f (Cube.scale (1 - (u : ℝ)) t)) = _
    rw [ite_eq_left this, hd0 t ht, add_zero]
  -- the dragged loop, based at `x`
  let g : Ω^ N X x := ⟨⟨fun t => G (0, t), hG.comp (Continuous.prodMk_right 0)⟩, fun t ht => by
    change G (0, t) = x
    rw [hGb 0 t ht, Set.Icc.coe_zero, Path.extend_zero]⟩
  obtain ⟨F⟩ := hx g
  let H₁ : ContinuousMap.Homotopy f.1 g.1 :=
    { toFun := fun q => G (unitInterval.symm q.1, q.2)
      continuous_toFun := hG.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        continuous_snd)
      map_zero_left := fun t => by
        change (if d t ≤ 1 - ((unitInterval.symm 0 : I) : ℝ) then
          α.extend (((unitInterval.symm 0 : I) : ℝ) + d t)
          else f (Cube.scale (1 - ((unitInterval.symm 0 : I) : ℝ)) t)) = f t
        rw [unitInterval.symm_zero, Set.Icc.coe_one, sub_self, Cube.scale_zero]
        split_ifs with hd
        · have hd' : d t = 0 := le_antisymm hd (hdnn t)
          have hr : Cube.rad t = 1 := by
            have : 2 * (1 - Cube.rad t) = 0 := hd'
            linarith
          have ht : Cube.scale 0 t ∈ Cube.boundary N :=
            Cube.scale_mem_boundary le_rfl (by rw [hr]; norm_num)
          rw [Cube.scale_zero] at ht
          rw [hd', add_zero, Path.extend_one]
          exact (f.2 t ht).symm
        · rfl
      map_one_left := fun t => by
        change G (unitInterval.symm 1, t) = G (0, t)
        rw [unitInterval.symm_one] }
  let F' : ContinuousMap.Homotopy g.1 (ContinuousMap.const (I^N) x) := F.toHomotopy
  refine GenLoop.homotopic_const_of_homotopy f (H₁.trans F') fun s t ht t' ht' => ?_
  rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · change G (_, t) = G (_, t')
    rw [hGb _ t ht, hGb _ t' ht']
  · change F (_, t) = F (_, t')
    rw [F.eq_fst _ ht, F.eq_fst _ ht']
    exact (g.2 t ht).trans (g.2 t' ht').symm

end HomotopyGroup

/-- Triviality of higher homotopy groups descends along a covering: let
`p : E → X` be a covering map and let `N` have at least two elements.  If the homotopy group
`HomotopyGroup N E e` is trivial then so is `HomotopyGroup N X (p e)`.  Indeed a generalized
loop of `X` lifts to the simply connected cube; the lift is constant on the boundary of the
cube, which is connected, so it is a generalized loop of `E`. -/
theorem IsCoveringMap.subsingleton_homotopyGroup_base {E : Type*} [TopologicalSpace E] {p : E → X}
    (hp : IsCoveringMap p) [Nontrivial N] (e : E)
    (h : Subsingleton (HomotopyGroup N E e)) : Subsingleton (HomotopyGroup N X (p e)) := by
  have hc : Continuous p := hp.continuous
  rw [HomotopyGroup.subsingleton_iff] at h ⊢
  intro g
  have := Cube.simplyConnectedSpace N
  have := Cube.locallyPathConnectedSpace N
  have h0 : (fun _ => 0 : I^N) ∈ Cube.boundary N := Cube.zero_mem_boundary
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts g.1 (fun _ => 0) e (g.2 _ h0).symm
  have hconst : ∀ y ∈ Cube.boundary N, F y = e := by
    intro y hy
    rw [← hF0]
    refine hp.constOn_of_comp Cube.isPreconnected_boundary F.continuous.continuousOn ?_ hy h0
    intro a ha a' ha'
    have h1 : p (F a) = g.1 a := congrFun hF a
    have h2 : p (F a') = g.1 a' := congrFun hF a'
    rw [h1, h2, g.2 a ha, g.2 a' ha']
  have hG := h ⟨F,hconst⟩
  obtain ⟨H⟩ := hG
  exact ⟨(H.compContinuousMap ⟨p,hc⟩).cast (ContinuousMap.ext fun t => congrFun hF t) rfl⟩

end CatLib
