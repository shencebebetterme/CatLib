/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 17:44:45 +08:00
-/
module

public import CatLib.BraidGroup.Configuration.ClusterRotation
public import CatLib.BraidGroup.Configuration.Asphericity

/-! # Moving a separated cluster

The space of configurations with a specified cluster and a separating
center is path connected. Interpolate along a path in the parameter plane
avoiding the finite set of collisions. A common scale on all the inner
points keeps the cluster separated throughout and fixes both endpoints.
-/

@[expose] public section
noncomputable section
open Function Set
open scoped unitInterval
namespace CatLib.PlaneConfiguration

private theorem avoid {ι : Type*} [Finite ι] (x y : ι → ℂ) (hx : ∀ i, x i ≠ 0)
    (hy : ∀ i, y i ≠ 0) :
    ∃ p : Path (0 : ℂ) 1, ∀ t i, (1-p t)*x i + p t*y i ≠ 0 := by
  let B := fun i => {z : ℂ | (1-z)*x i + z*y i = 0}
  have hb (i) : (B i).Subsingleton := by
    intro z hz w hw
    change (1-z)*x i + z*y i = 0 at hz
    change (1-w)*x i + w*y i = 0 at hw
    have h : (z-w)*(y i-x i) = 0 := by linear_combination hz - hw
    rcases mul_eq_zero.mp h with h | h
    · exact sub_eq_zero.mp h
    rw [sub_eq_zero.mp h] at hz
    exact (hx i (by linear_combination hz)).elim
  have hc := (finite_iUnion fun i => (hb i).finite).countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) (E := ℂ)
  obtain ⟨p,hp⟩ := hc.joinedIn (x := 0) (y := 1) (by simp [B,hx]) (by simp [B,hy])
  exact ⟨p,fun t i h => hp t (mem_iUnion.mpr ⟨i,h⟩)⟩

variable {n : ℕ}

private theorem interpolate (a b : Ordered n) :
    ∃ f : Path a b, ∀ t i, a.val i ≠ 0 → b.val i ≠ 0 → (f t).val i ≠ 0 := by
  let J := {q : Fin n × Fin n // q.1 ≠ q.2} ⊕
    {i : Fin n // a.val i ≠ 0 ∧ b.val i ≠ 0}
  let x (c : Ordered n) : J → ℂ :=
    Sum.elim (fun q => c.val q.val.1 - c.val q.val.2) (fun i => c.val i.val)
  obtain ⟨p,hp⟩ := avoid (x a) (x b)
    (Sum.rec (fun q => sub_ne_zero.mpr (a.property.ne q.property)) (fun i => i.property.1))
    (Sum.rec (fun q => sub_ne_zero.mpr (b.property.ne q.property)) (fun i => i.property.2))
  let f (t : I) (i : Fin n) := (1-p t)*a.val i + p t*b.val i
  have hi (t) : Injective (f t) := by
    intro i j e
    by_contra h
    apply hp t (.inl ⟨(i,j),h⟩)
    dsimp [x]
    unfold f at e
    linear_combination e
  let q : Path a b := {
    toFun t := ⟨f t,hi t⟩
    continuous_toFun := (show Continuous f by unfold f; fun_prop).subtype_mk _
    source' := Subtype.ext (funext fun i => by simp [f])
    target' := Subtype.ext (funext fun i => by simp [f]) }
  exact ⟨q,fun t i h k => hp t (.inr ⟨i,h,k⟩)⟩

private theorem scale {ι : Type*} (s : Finset ι) {x y : ι → I → ℝ}
    (hx : ∀ i, Continuous (x i)) (hy : ∀ i, Continuous (y i))
    (hp : ∀ i t, 0 ≤ x i t) (hq : ∀ i t, 0 < y i t)
    (h₀ : ∀ i, x i 0 < y i 0) (h₁ : ∀ i, x i 1 < y i 1) :
    ∃ r : I → ℝ, Continuous r ∧ r 0 = 1 ∧ r 1 = 1 ∧ (∀ t, 0 < r t) ∧
      ∀ i ∈ s, ∀ t, r t * x i t < y i t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, continuous_const, rfl,rfl,fun _ => one_pos,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨r,hr,h0,h1,hpos,h⟩ := ih
    let e := min (y i 0 - x i 0) (y i 1 - x i 1)
    have he : 0 < e := lt_min (sub_pos.mpr (h₀ i)) (sub_pos.mpr (h₁ i))
    have hne (t) : 0 < x i t + e := add_pos_of_nonneg_of_pos (hp i t) he
    let v (t : I) := y i t / (x i t + e)
    have hv : Continuous v := (hy i).div ((hx i).add continuous_const) (fun t => (hne t).ne')
    have hvp (t) : 0 < v t := div_pos (hq i t) (hne t)
    refine ⟨fun t => min (r t) (v t), hr.min hv, ?_, ?_,
      fun t => lt_min (hpos t) (hvp t), ?_⟩
    · dsimp only
      rw [h0,min_eq_left]
      exact (one_le_div (hne 0)).mpr (by have : e ≤ y i 0 - x i 0 := min_le_left _ _; linarith)
    · dsimp only
      rw [h1,min_eq_left]
      exact (one_le_div (hne 1)).mpr (by have : e ≤ y i 1 - x i 1 := min_le_right _ _; linarith)
    intro j hj t
    dsimp only
    rcases Finset.mem_insert.mp hj with rfl | hj
    · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) (hp _ _))
      have hg := mul_lt_mul_of_pos_left (show x j t < x j t + e by linarith) (hvp t)
      rwa [show v t * (x j t + e) = y j t from div_mul_cancel₀ _ (hne t).ne'] at hg
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left _ _) (hp _ _)) (h j hj t)

/-- The center is part of the data that is allowed to move. -/
theorem Separated.join {a b : Ordered n} {A : Set (Fin n)} {c d : ℂ}
    (ha : Separated a A c) (hb : Separated b A d) :
    ∃ p : Path a b, ∃ z : Path c d, ∀ t, Separated (p t) A (z t) := by
  classical
  let a' : Ordered n := ⟨fun i => a.val i - c, fun _ _ e => a.property (sub_left_inj.mp e)⟩
  let b' : Ordered n := ⟨fun i => b.val i - d, fun _ _ e => b.property (sub_left_inj.mp e)⟩
  obtain ⟨f,hf⟩ := interpolate a' b'
  let J := A × (Aᶜ : Set (Fin n))
  let x (i : J) (t : I) := ‖(f t).val i.1.val‖
  let y (i : J) (t : I) := ‖(f t).val i.2.val‖
  have hc (i : Fin n) : Continuous fun t => (f t).val i :=
    (continuous_apply i).comp f.continuous.subtype_val
  have h0 (i : J) : x i 0 < y i 0 := by
    simp only [x,y,f.source]
    exact ha _ i.1.property _ i.2.property
  have h1 (i : J) : x i 1 < y i 1 := by
    simp only [x,y,f.target]
    exact hb _ i.1.property _ i.2.property
  have hy (i : J) (t : I) : 0 < y i t := by
    apply norm_pos_iff.mpr
    apply hf
    · exact norm_pos_iff.mp ((norm_nonneg _).trans_lt (ha _ i.1.property _ i.2.property))
    · exact norm_pos_iff.mp ((norm_nonneg _).trans_lt (hb _ i.1.property _ i.2.property))
  obtain ⟨r,hr,hr0,hr1,hpos,h⟩ := scale (ι := J) Finset.univ (x := x) (y := y)
    (fun i => (hc _).norm) (fun i => (hc _).norm) (fun _ _ => norm_nonneg _) hy h0 h1
  let z : Path c d := {
    toFun t := (1-(t : ℝ) : ℂ)*c + (t : ℝ)*d
    continuous_toFun := by fun_prop
    source' := by simp
    target' := by simp }
  let g (t : I) (i : Fin n) := z t + swivel (f t) A 0 (r t) i
  have hs (t) : ∀ i ∈ A, ∀ j ∉ A, ‖g t i - z t‖ < ‖g t j - z t‖ := by
    intro i hi j hj
    simp only [g,add_sub_cancel_left, swivel_of_mem _ hi, swivel_of_notMem _ hj,zero_add,
      sub_zero,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hpos t).le]
    exact h (⟨⟨i,hi⟩,⟨j,hj⟩⟩ : J) (Finset.mem_univ _) t
  have hg (t) : Injective (g t) := by
    intro i j e
    have hn : (r t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos t).ne'
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · exact (f t).property (by simpa [g,swivel,hi,hj,hn] using e)
    · exact ((hs t i hi j hj).ne (by rw [e])).elim
    · exact ((hs t j hj i hi).ne (by rw [e])).elim
    · exact (f t).property (by simpa [g,swivel,hi,hj] using e)
  refine ⟨{ toFun := fun t => ⟨g t,hg t⟩, continuous_toFun := ?_,
            source' := ?_, target' := ?_ },z,hs⟩
  · refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact z.continuous.add ((continuous_apply i).comp
      (continuous_swivel A f.continuous continuous_const (Complex.continuous_ofReal.comp hr)))
  · exact Subtype.ext (funext fun i => by simp [g,hr0,a'])
  · exact Subtype.ext (funext fun i => by simp [g,hr1,b'])

end CatLib.PlaneConfiguration
