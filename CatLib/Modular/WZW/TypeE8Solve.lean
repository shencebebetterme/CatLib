/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:20:27 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8FiveInterface
public import CatLib.Modular.WZW.TypeE8CriticalData
public import CatLib.Modular.WZW.TypeE8ForkData
public import CatLib.Modular.WZW.TypeE8Three
public import CatLib.Modular.WZW.TypeE8Regular
public import CatLib.Modular.WZW.TypeE8Residual

/-! # All E₈ adjoint rows satisfy the dimension-weighted Verlinde rule -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType
open CategoryTheory MonoidalCategory Limits QuantumGroup QuantumGroup.Lusztig FusionCenter
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : ℕ} (hk : 2 ≤ k)
local notation "V" => adjoint hk
local notation "L" => Weight E₈ k
local notation "W" => Weight E₈ (k+1)
local notation "K" => le_trans (by decide : 1 ≤ 2) hk
local notation "C" => E₈.TypeOneModules k

private theorem divide_tests {a : L} {f : W → ℂ} (g : W → ℂ) (h : g ∈ tests f) :
    g ∈ tests (fun x => f x / (a.qdim : ℂ)) := by
  change ∑ x, f x * g x = 0 at h
  change ∑ x, f x / (a.qdim : ℂ) * g x = 0
  simp_rw [div_mul_eq_mul_div,← Finset.sum_div,h,zero_div]

theorem solve_five (T : Five) (h : T.Valid) (hl : 4 ≤ k) (hg : T.Regular (v k))
    (a : L) (b : Before hk a) (ha : a.val = T.source)
    (hn : ∀ i : Fin 5, i = 3 ∨ i = 4 → 9 < (T.idx i).val ∧ T.idx i ≠ 23)
    (r : Row hk a)
    (hs : ∀ x, r.diff x ≠ 0 → (x = closedLabel a ∧ E₈.level a.val = k) ∨
      ∃ i, x.degree = a.degree + eps (T.idx i))
    (x : W) : r.diff x = 0 := by
  let f (z : W) := r.diff z / (a.qdim : ℂ)
  have nz (z : W) (hz : f z ≠ 0) : r.diff z ≠ 0 := fun e => hz (by unfold f;rw [e,zero_div])
  have pos := Complex.ofReal_ne_zero.mpr a.qdim_pos.ne'
  obtain ⟨ho,hr,hi,hp⟩ := r.row_tests
  refine (div_eq_zero_iff.mp (show f x = 0 from ?_)).resolve_right pos
  refine T.solve_support h hl hg a ha f (ratio a) (ratio_step a) (ratio_fold a)
    (fun z hz => hs z (nz z hz)) ?_ (divide_tests _ ho)
    (divide_tests _ hr) (divide_tests _ hi) (divide_tests _ hp) x
  intro z i he hj hz
  obtain ⟨lo,ne⟩ := hn i he
  have hknown := b.known hk z (T.idx i) hj (not_new a _ lo ne)
  obtain ⟨c,hc,e⟩ := r.missing (b.accurate hk) z hknown (true,T.idx i) hj (nz z hz)
  refine ⟨c,hc,?_⟩
  unfold f
  rw [e,neg_mul,neg_div,mul_div_cancel_left₀ _ pos]

theorem solve_fork (a : L) (b : Before hk a) (ha : a.val = ![1,1,0,0,0,0,0,0]) :
    Solved hk a := by
  have h : 5 ≤ k := by
    have := a.property
    rw [ha,level_eq] at this
    exact this
  have hl : 35 ≤ E₈.shiftedLevel k := by rw [shiftedLevel,dualCoxeter_E₈];omega
  intro r
  apply solve_five hk Fork.data Fork.valid (by omega) (Fork.regular hl (v_primitive k))
    a b ha (by decide +kernel) r
  intro x hx
  rcases b.fork_support hk ha r x hx with h|⟨j,hj,he⟩
  · exact Or.inl h
  right
  rcases hj with rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,he⟩
  · exact ⟨1,he⟩
  · exact ⟨2,he⟩
  · exact ⟨3,he⟩
  exact ⟨4,he⟩

theorem solve_critical (a : L) (b : Before hk a) (n : ℕ)
    (ha : a.val = ![n,0,0,0,0,0,0,1]) : Solved hk a := by
  intro r
  by_cases he : n = 1
  · subst n
    have h : 4 ≤ k := by
      have := a.property
      rw [ha,level_eq] at this
      exact this
    have hl : 34 ≤ E₈.shiftedLevel k := by rw [shiftedLevel,dualCoxeter_E₈];omega
    apply solve_five hk Critical.data Critical.valid h (Critical.regular hl (v_primitive k))
      a b ha (by decide +kernel) r
    intro x hx
    rcases b.critical_support hk 1 ha r x hx with h|⟨j,hj,hx'⟩
    · exact Or.inl h
    right
    rcases hj with rfl|rfl|rfl|⟨_,rfl|rfl⟩
    · exact ⟨0,hx'⟩
    · exact ⟨1,hx'⟩
    · exact ⟨2,hx'⟩
    · exact ⟨3,hx'⟩
    exact ⟨4,hx'⟩
  apply three_zero hk a r n ha
  intro x hx
  simpa only [he,false_and,or_false] using b.critical_support hk n ha r x hx

theorem solved_of_before (a : L) (b : Before hk a) : Solved hk a := by
  by_cases hc : ∃ n, a.val = ![n,0,0,0,0,0,0,1]
  · obtain ⟨n,hn⟩ := hc
    exact solve_critical hk a b n hn
  by_cases hf : a.val = ![1,1,0,0,0,0,0,0]
  · exact solve_fork hk a b hf
  exact regular hk a b hc hf

theorem solved_layer (a : L) (l : Layer hk (E₈.level a.val)) : Accurate a ∧ Solved hk a := by
  induction a using WellFounded.induction (measure (size (k := k))).wf with
  | h a ih =>
    have b : Before hk a := ⟨l,fun c h lt => ih c lt (h.symm ▸ l)⟩
    exact ⟨b.accurate hk,solved_of_before hk a b⟩

theorem all_rows (a : L) : Accurate a ∧ Solved hk a := by
  induction a using WellFounded.induction (measure (fun b : L => E₈.level b.val)).wf with
  | h a ih => exact solved_layer hk a ih

end CatLib.WZW.TypeE8
