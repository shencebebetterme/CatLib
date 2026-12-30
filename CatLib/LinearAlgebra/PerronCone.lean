/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:34:10 +08:00
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! # A Perron eigenline in a closed cone

Maximize the lower bound for the ratio of two vectors in the order.
Compactifying the ratio as `r / (1 + r)` avoids any compatibility
assumption between order and norm. Strict positivity makes the residual
at a maximizer zero, and makes any two positive eigenvectors proportional.
-/

@[expose] public section
noncomputable section
namespace CatLib.PerronCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [PartialOrder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [OrderClosedTopology E]

omit [IsOrderedAddMonoid E] in
/-- The largest nonnegative scale at which the first vector is bounded
by the second, as the pair varies over a compact space. -/
theorem max_scale {X : Type*} [TopologicalSpace X] {K : Set X} (c : IsCompact K)
    (n : K.Nonempty) {u v : X → E} (cu : Continuous u) (cv : Continuous v)
    (hu : ∀ x ∈ K, 0 < u x) (hv : ∀ x ∈ K, 0 ≤ v x) :
    ∃ x ∈ K, ∃ r : ℝ, 0 ≤ r ∧ r • u x ≤ v x ∧
      ∀ y ∈ K, ∀ t : ℝ, 0 ≤ t → t • u y ≤ v y → t ≤ r := by
  let F := (Set.Icc (0 : ℝ) 1 ×ˢ K) ∩
    {p : ℝ × X | p.1 • u p.2 ≤ (1 - p.1) • v p.2}
  have hc : IsCompact F := by
    apply (isCompact_Icc.prod c).inter_right
    exact isClosed_le (by fun_prop) (by fun_prop)
  obtain ⟨x,hx⟩ := n
  have mem : (0,x) ∈ F :=
    ⟨⟨⟨le_rfl,zero_le_one⟩,hx⟩,by simp [hv x hx]⟩
  obtain ⟨⟨a,z⟩,hz,bound⟩ := hc.exists_isMaxOn ⟨_,mem⟩ continuous_fst.continuousOn
  have hzk : z ∈ K := hz.1.2
  have ha : a • u z ≤ (1 - a) • v z := hz.2
  have ha1 : 0 < 1 - a := by
    refine sub_pos.mpr (lt_of_le_of_ne hz.1.1.2 ?_)
    intro h
    rw [h,one_smul,sub_self,zero_smul] at ha
    exact (hu z hzk).not_ge ha
  refine ⟨z,hzk,a / (1 - a),div_nonneg hz.1.1.1 ha1.le,?_,?_⟩
  · have h := smul_le_smul_of_nonneg_left ha (inv_pos.mpr ha1).le
    rwa [inv_smul_smul₀ ha1.ne',smul_smul,← div_eq_inv_mul] at h
  · intro y hy t ht h
    have d : 0 < 1 + t := by positivity
    have hm : (t / (1 + t),y) ∈ F := by
      refine ⟨⟨⟨div_nonneg ht d.le,(div_le_one d).mpr (by linarith)⟩,hy⟩,?_⟩
      change (t / (1 + t)) • u y ≤ (1 - t / (1 + t)) • v y
      rw [show 1 - t / (1 + t) = (1 + t)⁻¹ by field_simp; ring,div_eq_inv_mul,← smul_smul]
      exact smul_le_smul_of_nonneg_left h (inv_pos.mpr d).le
    have e : t / (1 + t) ≤ a := bound hm
    rw [div_le_iff₀ d] at e
    rw [le_div_iff₀ ha1]
    linarith


/-- A positive nonzero vector maps to a vector dominating a positive
multiple of every positive vector. No lattice operations are required. -/
def StronglyPositive (T : E →ₗ[ℝ] E) : Prop :=
  ∀ x, 0 < x → 0 < T x ∧ ∀ y, 0 < y → ∃ r : ℝ, 0 < r ∧ r • y ≤ T x

variable {T : E →ₗ[ℝ] E} (h : StronglyPositive T)

include h in
theorem proportional {x y : E} (hx : 0 < x) (hy : 0 < y)
    {r : ℝ} (hr : 0 < r) (ex : T x = r • x) (ey : T y ≤ r • y) :
    ∃ c : ℝ, 0 < c ∧ y = c • x := by
  obtain ⟨_,_,c,hc,e,bound⟩ := max_scale (K := ({()} : Set Unit))
    isCompact_singleton (Set.singleton_nonempty ()) (continuous_const (y := x))
    (continuous_const (y := y)) (fun _ _ => hx) (fun _ _ => hy.le)
  have step : y - c • x = 0 := by
    by_contra hn
    have pos : 0 < y - c • x := lt_of_le_of_ne (sub_nonneg.mpr e) (Ne.symm hn)
    obtain ⟨b,hb,le⟩ := (h _ pos).2 (r • x) (lt_of_le_of_ne (smul_nonneg hr.le hx.le) (smul_ne_zero hr.ne' hx.ne').symm)
    rw [map_sub,map_smul,ex,smul_comm c r,smul_comm b] at le
    have le := le.trans (sub_le_sub_right ey _)
    rw [← smul_sub] at le
    have m := smul_le_smul_of_nonneg_left le (inv_pos.mpr hr).le
    rw [inv_smul_smul₀ hr.ne',inv_smul_smul₀ hr.ne'] at m
    have bad := bound () rfl (b + c) (add_nonneg hb.le hc) (by
      rw [add_smul]
      exact le_sub_iff_add_le.mp m)
    exact (not_lt.mpr bad) (lt_add_of_pos_left c hb)
  refine ⟨c,lt_of_le_of_ne hc ?_,sub_eq_zero.mp step⟩
  rintro rfl
  exact hy.ne (by simpa using (sub_eq_zero.mp step).symm)

section
variable [FiniteDimensional ℝ E]

include h

omit [IsOrderedAddMonoid E] in
/-- Maximize the order lower bound on the closed cone cut by the unit sphere. -/
theorem exists_maximal {w : E} (hw : 0 < w) :
    ∃ x, 0 < x ∧ ∃ r : ℝ, 0 ≤ r ∧ r • x ≤ T x ∧
      ∀ y, 0 < y → ∀ t : ℝ, 0 ≤ t → t • y ≤ T y → t ≤ r := by
  let K := Metric.sphere (0 : E) 1 ∩ Set.Ici 0
  have mem {x : E} (hx : 0 < x) : ‖x‖⁻¹ • x ∈ K := by
    have nz := norm_pos_iff.mpr hx.ne'
    refine ⟨?_,smul_nonneg (inv_pos.mpr nz).le hx.le⟩
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr nz).le]
    exact inv_mul_cancel₀ nz.ne'
  have pos (x) (hx : x ∈ K) : 0 < x := by
    refine lt_of_le_of_ne hx.2 ?_
    rintro rfl
    have z := hx.1
    simp at z
  have hc : IsCompact K := (isCompact_sphere (0 : E) 1).inter_right isClosed_Ici
  obtain ⟨x,hx,r,hr,e,bound⟩ := max_scale hc ⟨_,mem hw⟩ continuous_id
    T.continuous_of_finiteDimensional pos (fun y hy => (h y (pos _ hy)).1.le)
  refine ⟨x,pos x hx,r,hr,e,?_⟩
  intro y hy t ht le
  apply bound _ (mem hy) t ht
  change t • (‖y‖⁻¹ • y) ≤ T (‖y‖⁻¹ • y)
  rw [map_smul,smul_comm t]
  exact smul_le_smul_of_nonneg_left le (by positivity)

/-- Strict positivity turns maximality into an eigenvector equation.
Every positive eigenvector lies on this ray and has this eigenvalue. -/
theorem eigenline {w : E} (hw : 0 < w) :
    ∃ (r : ℝ) (x : E), 0 < r ∧ 0 < x ∧ T x = r • x ∧
      ∀ y, 0 < y → ∀ s : ℝ, T y = s • y → s = r ∧ ∃ c : ℝ, 0 < c ∧ y = c • x := by
  obtain ⟨x,hx,r,hr,le,bound⟩ := exists_maximal h hw
  have pos := (h _ hx).1
  have eq : T x = r • x := by
    by_contra hn
    have z : 0 < T x - r • x :=
      lt_of_le_of_ne (sub_nonneg.mpr le) (Ne.symm (sub_ne_zero.mpr hn))
    obtain ⟨b,hb,m⟩ := (h _ z).2 _ pos
    rw [map_sub,map_smul] at m
    exact (not_lt.mpr (bound _ pos (b + r) (add_nonneg hb.le hr)
      (by rw [add_smul]; exact le_sub_iff_add_le.mp m))) (lt_add_of_pos_left r hb)
  have hr' : 0 < r := lt_of_le_of_ne hr fun e => pos.ne' (by rw [eq,← e,zero_smul])
  refine ⟨r,x,hr',hx,eq,?_⟩
  intro y hy s ey
  have hs : s ≤ r := by
    rcases le_total s 0 with h'|h'
    · exact h'.trans hr
    · exact bound _ hy s h' ey.ge
  obtain ⟨c,hc,p⟩ := proportional h hx hy hr' eq
    (ey.le.trans (smul_le_smul_of_nonneg_right hs hy.le))
  refine ⟨smul_left_injective ℝ hy.ne' ?_,c,hc,p⟩
  change s • y = r • y
  rw [← ey,p,map_smul,eq,smul_comm]

end
end CatLib.PerronCone
