/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:22:13 +08:00
-/
module

public import CatLib.NumberTheory.UltrametricDeterminant
import all CatLib.NumberTheory.UltrametricDeterminant
public import CatLib.FusionCategory.Frobenius.UltrametricBasis
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.Algebra.Exact.Basic

/-! # Relative determinant values for nonarchimedean norms

The determinant change in §7 of Hexagon 2612.01644v2 is independent
of the fixed determinant vector. For two splittings inducing the same
inclusion and projection, the change of basis is block triangular.
This gives additivity under restriction followed by quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open Module
open scoped NNReal

variable {k : Type*} [Field k] (v : AbsoluteValue k ℝ)
    {U V W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
    {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ]

private theorem det_abv_ne_zero (e f : Basis ι k U) : v (e.toMatrix f).det ≠ 0 := by
  have he : (e.toMatrix f).det * (f.toMatrix e).det = 1 := by
    rw [← Matrix.det_mul, Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]
  exact (v.pos_iff.mpr (left_ne_zero_of_mul_eq_one he)).ne'

@[simp] theorem detValue_self (e : Basis ι k U) : detValue v e e = 0 := by
  simp [detValue]

/-- The determinant value is unchanged on replacing the orthonormal basis. -/
theorem detValue_eq_of_coordSupNorm_eq (hv : IsNonarchimedean v) (e f b : Basis ι k U)
    (h : ∀ x, coordSupNorm v e x = coordSupNorm v f x) :
    detValue v e b = detValue v f b :=
  congrArg (fun z => -Real.log z) (abv_det_eq_of_coordSupNorm_eq v hv e f h b)

/-- Composition law for the transition determinant. -/
theorem detValue_trans (e f b : Basis ι k U) :
    detValue v e b = detValue v e f + detValue v f b := by
  unfold detValue
  rw [← e.toMatrix_mul_toMatrix f b, Matrix.det_mul, map_mul,
    Real.log_mul (det_abv_ne_zero v e f) (det_abv_ne_zero v f b), neg_add]

/-- The fixed determinant vector cancels in a difference of values. -/
theorem detValue_sub_eq (e f b : Basis ι k U) :
    detValue v e b - detValue v f b = detValue v e f := by
  rw [detValue_trans v e f b, add_sub_cancel_right]

theorem detValue_sub_independent (e f b c : Basis ι k U) :
    detValue v e b - detValue v f b = detValue v e c - detValue v f c := by
  rw [detValue_sub_eq, detValue_sub_eq]

theorem detValue_congr (hv : IsNonarchimedean v) (e f e' f' : Basis ι k U)
    (he : ∀ x, coordSupNorm v e x = coordSupNorm v e' x)
    (hf : ∀ x, coordSupNorm v f x = coordSupNorm v f' x) :
    detValue v e f = detValue v e' f' := by
  rw [← detValue_sub_eq v e f f', detValue_eq_of_coordSupNorm_eq v hv e e' f' he,
    detValue_eq_of_coordSupNorm_eq v hv f f' f' hf, detValue_self, sub_zero]

theorem detValue_nonneg (hv : IsNonarchimedean v) (e f : Basis ι k U)
    (h : ∀ x, coordSupNorm v e x ≤ coordSupNorm v f x) : 0 ≤ detValue v e f := by
  simpa using detValue_le_of_coordSupNorm_le v hv e f f 0 (fun x => by simpa using h x)

theorem detValue_reindex (e f : Basis ι k U) (t : ι ≃ κ) :
    detValue v (e.reindex t) (f.reindex t) = detValue v e f := by
  have eq : (e.reindex t).toMatrix (f.reindex t) =
      (e.toMatrix f).submatrix t.symm t.symm := by
    ext i j
    simp [Basis.toMatrix_apply]
  rw [detValue, eq, Matrix.det_submatrix_equiv_self]
  rfl

omit [DecidableEq ι] [DecidableEq κ] in
theorem coordSupNorm_reindex (e : Basis ι k U) (t : ι ≃ κ) (x : U) :
    coordSupNorm v (e.reindex t) x = coordSupNorm v e x := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    apply NNReal.coe_le_coe.mp
    change v ((e.reindex t).repr x i) ≤ _
    simpa using coeff_le_coordSupNorm v e x (t.symm i)
  · apply Finset.sup_le
    intro i _
    apply NNReal.coe_le_coe.mp
    change v (e.repr x i) ≤ _
    simpa using coeff_le_coordSupNorm v (e.reindex t) x (t i)

theorem detValue_map (e f : Basis ι k V) (t : V ≃ₗ[k] U) :
    detValue v (e.map t) (f.map t) = detValue v e f := by
  have h : (e.map t).toMatrix (f.map t) = e.toMatrix f := by
    ext i j
    simp [Basis.toMatrix_apply]
  rw [detValue, h]
  rfl

/-- The splittings can differ on the quotient lifts. Their discrepancy
appears only in the upper right block of the transition matrix. -/
theorem detValue_split (e f : Basis ι k V) (a b : Basis κ k W)
    (s t : (V × W) ≃ₗ[k] U)
    (hl : ∀ x, t (x, 0) = s (x, 0))
    (hr : ∀ y, (s.symm (t (0, y))).2 = y) :
    detValue v ((e.prod a).map s) ((f.prod b).map t) =
      detValue v e f + detValue v a b := by
  let M : Matrix ι κ k := Matrix.of fun i j => e.repr (s.symm (t (0, b j))).1 i
  have eq : ((e.prod a).map s).toMatrix ((f.prod b).map t) =
      Matrix.fromBlocks (e.toMatrix f) M 0 (a.toMatrix b) := by
    rw [Basis.toMatrix_map]
    ext i j
    cases i <;> cases j <;>
      simp [Basis.toMatrix_apply, M, hl, hr]
  unfold detValue
  rw [eq, Matrix.det_fromBlocks_zero₂₁, map_mul,
    Real.log_mul (det_abv_ne_zero v e f) (det_abv_ne_zero v a b), neg_add]

theorem detValue_prod (e f : Basis ι k V) (a b : Basis κ k W) :
    detValue v (e.prod a) (f.prod b) = detValue v e f + detValue v a b := by
  exact (detValue_map v (e.prod a) (f.prod b) (LinearEquiv.refl k _)).symm.trans
    (detValue_split v _ _ _ _ _ _ (fun x => rfl) (fun y => rfl))

section Adapted
omit [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]

theorem coordSupNorm_le_iff (e : Basis ι k V) (x : V) (r : ℝ≥0) :
    coordSupNorm v e x ≤ r ↔ ∀ i, v (e.repr x i) ≤ r := by
  constructor
  · exact fun h i => (coeff_le_coordSupNorm v e x i).trans (NNReal.coe_le_coe.mpr h)
  · exact fun h => Finset.sup_le fun i _ => NNReal.coe_le_coe.mp (h i)

theorem coordSupNorm_add (hv : IsNonarchimedean v) (e : Basis ι k V) (x y : V) :
    coordSupNorm v e (x + y) ≤ max (coordSupNorm v e x) (coordSupNorm v e y) := by
  rw [coordSupNorm_le_iff]
  intro i
  rw [map_add, Finsupp.add_apply, NNReal.coe_max]
  exact (hv _ _).trans (max_le_max (coeff_le_coordSupNorm v e x i)
    (coeff_le_coordSupNorm v e y i))

theorem coordSupNorm_sub (hv : IsNonarchimedean v) (e : Basis ι k V) (x y : V) :
    coordSupNorm v e (x - y) ≤ max (coordSupNorm v e x) (coordSupNorm v e y) := by
  rw [coordSupNorm_le_iff]
  intro i
  rw [map_sub, Finsupp.sub_apply, sub_eq_add_neg, NNReal.coe_max]
  exact (hv _ _).trans (max_le_max (coeff_le_coordSupNorm v e x i)
    ((v.map_neg _).le.trans (coeff_le_coordSupNorm v e y i)))

theorem coordSupNorm_prod (e : Basis ι k V) (a : Basis κ k W) (x : V × W) :
    coordSupNorm v (e.prod a) x = max (coordSupNorm v e x.1) (coordSupNorm v a x.2) := by
  apply le_antisymm
  · rw [coordSupNorm_le_iff]
    rintro (i|j) <;> rw [NNReal.coe_max]
    · exact le_max_of_le_left (coeff_le_coordSupNorm v e x.1 i)
    · exact le_max_of_le_right (coeff_le_coordSupNorm v a x.2 j)
  · rw [max_le_iff, coordSupNorm_le_iff, coordSupNorm_le_iff]
    exact ⟨fun i => coeff_le_coordSupNorm v (e.prod a) x (.inl i),
      fun j => coeff_le_coordSupNorm v (e.prod a) x (.inr j)⟩

/-- The left and right bases present the restriction and the attained
quotient of the norm on the middle term. -/
structure InducedBases (i : V →ₗ[k] U) (p : U →ₗ[k] W)
    (d : Basis μ k U) (e : Basis ι k V) (a : Basis κ k W) : Prop where
  restrict : ∀ x, coordSupNorm v e x = coordSupNorm v d (i x)
  project : ∀ z, coordSupNorm v a (p z) ≤ coordSupNorm v d z
  lift : ∀ y, ∃ z, p z = y ∧ coordSupNorm v d z ≤ coordSupNorm v a y

theorem coordSupNorm_map_le (hv : IsNonarchimedean v) (e : Basis ι k V)
    (d : Basis μ k U) (f : V →ₗ[k] U) (h : ∀ j, coordSupNorm v d (f (e j)) ≤ 1)
    (x : V) : coordSupNorm v d (f x) ≤ coordSupNorm v e x := by
  rw [coordSupNorm_le_iff]
  intro i
  change v (d.coord i (f x)) ≤ _
  conv_lhs => rw [← e.sum_repr x, map_sum, map_sum]
  cases isEmpty_or_nonempty ι with
  | inl hι => simp
  | inr hι =>
    refine (hv.apply_sum_le_sup Finset.univ_nonempty).trans (Finset.sup'_le _ _ ?_)
    intro j _
    rw [map_smul, map_smul, smul_eq_mul, map_mul]
    have he : v (d.coord i (f (e j))) ≤ 1 :=
      (coordSupNorm_le_iff v _ _ _).mp (h j) i
    exact (mul_le_of_le_one_right (v.nonneg _) he).trans (coeff_le_coordSupNorm v e x j)

variable {v} {i : V →ₗ[k] U} {p : U →ₗ[k] W} {d : Basis μ k U}
    {e : Basis ι k V} {a : Basis κ k W}

/-- Lifting an orthonormal basis gives a contractive linear section. -/
theorem InducedBases.section_map (h : InducedBases v i p d e a) (hv : IsNonarchimedean v) :
    ∃ s : W →ₗ[k] U, (∀ y, p (s y) = y) ∧ ∀ y, coordSupNorm v d (s y) ≤ coordSupNorm v a y := by
  classical
  choose z hz hle using fun j => h.lift (a j)
  let s := a.constr k z
  have hs (j : κ) : s (a j) = z j := a.constr_basis k z j
  have hp : p.comp s = LinearMap.id := by
    apply a.ext
    intro j
    rw [LinearMap.comp_apply, hs, hz, LinearMap.id_apply]
  refine ⟨s, fun y => LinearMap.congr_fun hp y, coordSupNorm_map_le v hv a d s ?_⟩
  intro j
  rw [hs]
  exact (hle j).trans_eq (coordSupNorm_basis v a j)

/-- An adapted isometric splitting, with no chosen complement as input. -/
theorem InducedBases.splitting (h : InducedBases v i p d e a)
    (hv : IsNonarchimedean v) (hi : Function.Injective i) (hex : Function.Exact i p) :
    ∃ u : (V × W) ≃ₗ[k] U, (∀ x, u (x,0) = i x) ∧
      (∀ z, (u.symm z).2 = p z) ∧
      ∀ z, coordSupNorm v ((e.prod a).map u) z = coordSupNorm v d z := by
  obtain ⟨s, hs, hq⟩ := h.section_map hv
  have hp (x : V × W) : p (i.coprod s x) = x.2 := by
    rw [LinearMap.coprod_apply, map_add, hex.apply_apply_eq_zero, hs, zero_add]
  have bij : Function.Bijective (i.coprod s) := by
    constructor
    · rintro ⟨x,y⟩ ⟨x',y'⟩ eq
      have hy : y = y' := (hp _).symm.trans ((congrArg p eq).trans (hp _))
      subst y'
      exact Prod.ext (hi (add_right_cancel eq)) rfl
    · intro z
      obtain ⟨x, hx⟩ := (hex (z - s (p z))).mp (by rw [map_sub, hs, sub_self])
      exact ⟨(x,p z), (congrArg (· + s (p z)) hx).trans (sub_add_cancel _ _)⟩
  let u := LinearEquiv.ofBijective (i.coprod s) bij
  refine ⟨u, fun x => ?_, fun z => ?_, fun z => ?_⟩
  · change i x + s 0 = _
    simp
  · exact (hp (u.symm z)).symm.trans (congrArg p (u.apply_symm_apply z))
  · obtain ⟨⟨x,y⟩, rfl⟩ := u.surjective z
    have he : coordSupNorm v ((e.prod a).map u) (u (x,y)) =
        max (coordSupNorm v e x) (coordSupNorm v a y) := by
      change coordSupNorm v (e.prod a) (u.symm (u (x,y))) = _
      rw [u.symm_apply_apply, coordSupNorm_prod]
    rw [he, h.restrict]
    change max _ _ = coordSupNorm v d (i x + s y)
    have hy : coordSupNorm v a y ≤ coordSupNorm v d (i x + s y) := by
      have ht := h.project (i.coprod s (x,y))
      rw [hp] at ht
      exact ht
    apply le_antisymm
    · refine max_le ?_ hy
      have ht := coordSupNorm_sub v hv d (i x + s y) (s y)
      rw [add_sub_cancel_right, max_eq_left ((hq y).trans hy)] at ht
      exact ht
    · exact (coordSupNorm_add v hv d _ _).trans (max_le_max le_rfl (hq y))

theorem InducedBases.ordered {c : Basis μ k U} {f : Basis ι k V} {b : Basis κ k W}
    (hc : InducedBases v i p c e a) (hd : InducedBases v i p d f b)
    (h : ∀ z, coordSupNorm v c z ≤ coordSupNorm v d z) :
    (∀ x, coordSupNorm v e x ≤ coordSupNorm v f x) ∧
    (∀ y, coordSupNorm v a y ≤ coordSupNorm v b y) := by
  constructor
  · intro x
    rw [hc.restrict, hd.restrict]
    exact h _
  · intro y
    obtain ⟨z, rfl, hz⟩ := hd.lift y
    exact (hc.project z).trans ((h z).trans hz)

private theorem restricted_basis [Module.Finite k V] (w : AbsoluteValue k ℝ≥0)
    (hw : IsNonarchimedean w) (d : Basis μ k U)
    (hq : ∀ z, coordSupNorm v d z = Finset.univ.sup fun j => w (d.repr z j))
    (hv : ∀ x, (w x : ℝ) = v x) (i : V →ₗ[k] U) (hi : Function.Injective i) :
    ∃ b : Basis (Fin (finrank k V)) k V,
      ∀ x, coordSupNorm v b x = coordSupNorm v d (i x) := by
  obtain ⟨m, b, hb⟩ := orthonormal_of_injective w hw _ d hq i hi
  refine ⟨b.reindex (b.indexEquiv (finBasis k V)), fun x => ?_⟩
  rw [coordSupNorm_reindex, hb]
  exact congrArg (Finset.univ.sup) (funext fun j => NNReal.eq (hv (b.repr x j)).symm)

/-- With a coordinate norm on the middle space the induced bases always
exist. A contractive retraction eliminates the kernel component from
any linear section. This argument needs no complete scalar field. -/
theorem InducedBases.exists_of_exact [Module.Finite k V] [Module.Finite k W]
    (hv : IsNonarchimedean v) (hi : Function.Injective i) (hex : Function.Exact i p)
    (hp : Function.Surjective p) (d : Basis μ k U) :
    ∃ (e : Basis (Fin (finrank k V)) k V) (a : Basis (Fin (finrank k W)) k W),
      InducedBases v i p d e a := by
  let w : AbsoluteValue k ℝ≥0 := {
    toFun x := ⟨v x, v.nonneg x⟩
    map_mul' x y := NNReal.eq (map_mul v x y)
    nonneg' _ := bot_le
    eq_zero' x := ⟨fun h => v.eq_zero.mp (congrArg NNReal.toReal h),
      fun h => NNReal.eq (v.eq_zero.mpr h)⟩
    add_le' x y := NNReal.coe_le_coe.mp (v.add_le x y) }
  have hw : IsNonarchimedean w := fun x y => NNReal.coe_le_coe.mp (hv x y)
  let q := coordSupNorm v d
  have hq (z : U) : q z = Finset.univ.sup fun j => w (d.repr z j) := rfl
  obtain ⟨e, he⟩ := restricted_basis (v := v) w hw d hq (fun _ => rfl) i hi
  obtain ⟨R, hR, hle⟩ := retraction_on_orthonormal w hw q d hq i hi
  obtain ⟨t, ht⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hpt (y : W) : p (t y) = y := LinearMap.congr_fun ht y
  let s := t - i.comp (R.comp t)
  have hs (y : W) : p (s y) = y := by
    change p (t y - i (R (t y))) = y
    rw [map_sub, hex.apply_apply_eq_zero, sub_zero, hpt]
  have heq (z : U) : s (p z) = z - i (R z) := by
    obtain ⟨x, hx⟩ := (hex (t (p z) - z)).mp (by rw [map_sub, hpt, sub_self])
    have hx' := congrArg R hx
    rw [hR, map_sub] at hx'
    rw [hx', map_sub] at hx
    change t (p z) - i (R (t (p z))) = _
    calc
      _ = (t (p z) - z + z) - i (R (t (p z))) := by rw [sub_add_cancel]
      _ = _ := by rw [← hx, add_sub_right_comm, sub_right_comm, sub_self, zero_sub,
        neg_add_eq_sub]
  obtain ⟨a, ha⟩ := restricted_basis (v := v) w hw d hq (fun _ => rfl)
    s (Function.LeftInverse.injective (g := p) hs)
  refine ⟨e, a, he, fun z => ?_, fun y => ⟨s y, hs y, (ha y).symm.le⟩⟩
  rw [ha, heq]
  exact (coordSupNorm_sub v hv d z _).trans (max_le le_rfl (hle z))

end Adapted

/-- Relative determinant values add under restriction and quotient.
Each middle norm may give a different splitting of the same exact sequence. -/
theorem detValue_exact (hv : IsNonarchimedean v)
    {i : V →ₗ[k] U} {p : U →ₗ[k] W} (hi : Function.Injective i) (hex : Function.Exact i p)
    {c d : Basis μ k U} {e f : Basis ι k V} {a b : Basis κ k W}
    (hc : InducedBases v i p c e a) (hd : InducedBases v i p d f b) :
    detValue v c d = detValue v e f + detValue v a b := by
  obtain ⟨s, hs, ps, eqs⟩ := hc.splitting hv hi hex
  obtain ⟨t, ht, pt, eqt⟩ := hd.splitting hv hi hex
  let m := ((e.prod a).map s).indexEquiv c
  have hl (x : V) : t (x,0) = s (x,0) := (ht x).trans (hs x).symm
  have hr (y : W) : (s.symm (t (0,y))).2 = y := by
    rw [ps, ← pt, t.symm_apply_apply]
  refine (detValue_congr v hv c d (((e.prod a).map s).reindex m)
    (((f.prod b).map t).reindex m) ?_ ?_).trans ?_
  · intro z
    rw [coordSupNorm_reindex, eqs]
  · intro z
    rw [coordSupNorm_reindex, eqt]
  · rw [detValue_reindex]
    exact detValue_split v e f a b s t hl hr

/-- For ordered norms neither the restriction nor the quotient can
increase their nonnegative determinant difference. -/
theorem detValue_exact_le (hv : IsNonarchimedean v)
    {i : V →ₗ[k] U} {p : U →ₗ[k] W} (hi : Function.Injective i) (hex : Function.Exact i p)
    {c d : Basis μ k U} {e f : Basis ι k V} {a b : Basis κ k W}
    (hc : InducedBases v i p c e a) (hd : InducedBases v i p d f b)
    (h : ∀ z, coordSupNorm v c z ≤ coordSupNorm v d z) :
    (0 ≤ detValue v e f ∧ detValue v e f ≤ detValue v c d) ∧
    (0 ≤ detValue v a b ∧ detValue v a b ≤ detValue v c d) := by
  obtain ⟨hl, hr⟩ := hc.ordered hd h
  have h₁ := detValue_nonneg v hv e f hl
  have h₂ := detValue_nonneg v hv a b hr
  rw [detValue_exact v hv hi hex hc hd]
  exact ⟨⟨h₁, le_add_of_nonneg_right h₂⟩, ⟨h₂, le_add_of_nonneg_left h₁⟩⟩

end CatLib.Frobenius
