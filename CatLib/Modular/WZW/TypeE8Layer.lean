/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:14:34 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Edge
public import CatLib.Modular.WZW.TypeE8Early
public import CatLib.Modular.WZW.TypeE8Parents

/-! # E₈ induction on level and height -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType
open CategoryTheory MonoidalCategory Limits QuantumGroup QuantumGroup.Lusztig FusionCenter
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : ℕ} (hk : 2 ≤ k)
local notation "V" => adjoint hk
local notation "L" => Weight E₈ k
local notation "W" => Weight E₈ (k+1)
local notation "K" => le_trans (by decide : 1 ≤ 2) hk
local notation "C" => E₈.TypeOneModules k


section
variable {hk}

theorem Row.diagonal_eq {a : L} (r : Row hk a) (ha : Accurate a)
    (hl : E₈.level a.val < k) :
    r.diff (closedLabel a) = (a.qdim : ℂ) *
      ((Module.finrank ℂ (a.integrableModule ⟶ a.integrableModule ⊗ (V).integrableModule) : ℂ)
        - ((Finset.univ.filter fun i => a.val i ≠ 0).card : ℂ)) * (a.qdim : ℂ) := by
  rw [r.diff_eq _ (r.inside hl _),probeDifference_count,r.count_eq hl,adjoint_verlinde_self,
    ite_eq_right hl.ne,sub_zero,ha]
  change (a.qdim : ℂ) * ((Module.finrank ℂ
    (a.integrableModule ⟶ a.integrableModule ⊗ (V).integrableModule) : ℂ) * _) - _ = _
  ring

theorem Row.diagonal_nonpos {a : L} (r : Row hk a) (ha : Accurate a)
    (hl : E₈.level a.val < k) : RealNonpos (r.diff (closedLabel a)) := by
  refine ⟨a.qdim * ((Module.finrank ℂ
    (a.integrableModule ⟶ a.integrableModule ⊗ (V).integrableModule) : ℝ)
    - ((Finset.univ.filter fun i => a.val i ≠ 0).card : ℝ)) * a.qdim,?_,?_⟩
  · exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos a.qdim_pos.le
        (sub_nonpos.mpr (by exact_mod_cast diagonal_bound hk a))) a.qdim_pos.le
  rw [r.diagonal_eq ha hl]
  push_cast
  rfl

end

theorem accurate_step (a c : L) (ha : Accurate a) (h : Solved hk a)
    (i : Bool × Fin 120) (hi : c.degree = a.degree + step i) : Accurate c := by
  obtain ⟨r⟩ := row_nonempty hk a
  have hz := h r (closedLabel c)
  rw [r.edge_eq c i hi (r.occurs c i hi hz),ha,sub_eq_zero] at hz
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr a.qdim_pos.ne') hz

/-- All rows on strictly lower levels have been solved. -/
def Layer (d : ℕ) : Prop :=
  ∀ c : L, E₈.level c.val < d → Accurate c ∧ Solved hk c

/-- At a fixed level the smaller rows also supply wall dimensions. -/
structure Before (a : L) : Prop where
  lower : Layer hk (E₈.level a.val)
  prior (c : L) : E₈.level c.val = E₈.level a.val → size c < size a → Accurate c ∧ Solved hk c

theorem accurate_zero (a : L) (h : E₈.level a.val = 0) : Accurate a := by
  have eq : a = Weight.vacuum _ _ := Subtype.ext (funext fun j =>
    Nat.eq_zero_of_le_zero ((E₈.coord_le_level a.val j).trans h.le))
  subst a
  unfold Accurate
  rw [probeValue_dimension (E₈.longestAction k)]
  exact (E₈.longestAction k).minuscule_dimension _ (by intro i; simp)

theorem Before.earlier {a : L} (b : Before hk a) (c : L)
    (hl : E₈.level c.val ≤ E₈.level a.val) (hs : size c < size a) :
    Accurate c ∧ Solved hk c := by
  rcases hl.eq_or_lt with e|h
  · exact b.prior c e hs
  exact b.lower c h

theorem Before.accurate {a : L} (b : Before hk a) : Accurate a := by
  rcases (Nat.zero_le (E₈.level a.val)).eq_or_lt with h|h
  · exact accurate_zero a h.symm
  obtain ⟨c,hc,hs⟩ := label_step a h
  have hl := level_step c a _ hc
  obtain ⟨d,s⟩ := b.earlier hk c hl.1 hs
  exact accurate_step hk c a d s (true,preferred a) hc

theorem early_known (a : L) (x : W) (ha : Accurate a) (h : Solved hk a)
    (j : Fin 120) (he : x.degree = a.degree + eps j)
    (hj : j ∈ newIndices a) (le : j.val ≤ 7) : Known hk x := by
  refine ⟨?_,?_⟩
  · rintro c rfl
    exact accurate_step hk a c ha h (true,j) he
  intro hw
  obtain ⟨r⟩ := row_nonempty hk a
  obtain ⟨u,hu⟩ := early_occurs hk a x j he hj (Or.inl le)
  obtain ⟨i,rfl⟩ := r.label_of_highest x hu
  have hz := h r (r.label i)
  rw [r.diff_eq _ (r.off _ (ne_of_step a _ (true,j) he))] at hz
  exact probeDifference_wall (K) a (V) r.label i hw hz

private theorem pure_step :
    ∀ i : Fin 120, (∀ j : Fin 8, j ≠ 0 → eps i j ≤ 0) → i = 23 ∨ i = 119 := by
  decide +kernel

theorem Before.horizontal {a : L} (b : Before hk a) (c : L) (i : Fin 120)
    (he : c.degree = a.degree + eps i) (hl : E₈.level c.val = E₈.level a.val)
    (hn : i ∉ newIndices a) : Accurate c := by
  rcases (Nat.zero_le (E₈.level c.val)).eq_or_lt with h|h
  · exact accurate_zero c h.symm
  obtain ⟨d,hd,_⟩ := label_step c h
  have hd' := level_eq_add d c _ hd
  suffices stepLevel (preferred c) > 0 ∨ size d < size a by
    obtain ⟨dc,sc⟩ := this.elim (fun _ => b.lower d (by omega))
      (fun hs => b.earlier hk d (by omega) hs)
    exact accurate_step hk d c dc sc (true,preferred c) hd
  by_cases hp : preferred c = 23
  · have hz : c.val 1 = 0 ∧ c.val 2 = 0 ∧ c.val 3 = 0 ∧ c.val 4 = 0 ∧ c.val 5 = 0 ∧
        c.val 6 = 0 ∧ c.val 7 = 0 := by
      unfold preferred at hp
      split_ifs at hp <;> omega
    have hi := pure_step i fun j hj => by
      have e : (c.val j : ℤ) = (a.val j : ℤ) + eps i j := congrFun he j
      have z : c.val j = 0 := by fin_cases j <;> simp at hj ⊢ <;> omega
      omega
    rcases hi with rfl|rfl
    · exact (hn (hp ▸ preferred_mem a c (by rw [hp]; exact he))).elim
    have e₁ := size_eq_add a c _ he
    have e₂ := size_eq_add d c _ hd
    rw [hp] at e₂
    have : stepSize 119 < stepSize 23 := by decide +kernel
    omega
  left
  apply early_level
  have := newIndices_bound d _ (preferred_mem d c hd)
  omega

theorem Before.known {a : L} (b : Before hk a) (x : W) (i : Fin 120)
    (he : x.degree = a.degree + eps i) (hne : i ∉ newIndices a) : Known hk x := by
  rcases (level_step a x i he).1.eq_or_lt with hor|up
  · let c : L := ⟨x.val,hor.symm.le.trans a.property⟩
    exact known_interior hk c (b.horizontal hk c i he hor.symm hne)
  obtain ⟨c,j,hl,lt,hc,hj,le⟩ := earlier_parent a x i he up hne
  obtain ⟨dc,sc⟩ := b.earlier hk c hl lt
  exact early_known hk c x dc sc j hc hj le

theorem Before.positive {a : L} (b : Before hk a) (r : Row hk a) (x : W)
    (hx : r.diff x ≠ 0) (hne : x ≠ closedLabel a) : ∃ i, x.degree = a.degree + eps i := by
  obtain ⟨⟨s,i⟩,he⟩ := r.support x hx hne
  cases s
  · have eq : a.degree = x.degree + eps i := by rw [he];simp [step]
    have hl := (level_step x a i eq).1
    let c : L := ⟨x.val,hl.trans a.property⟩
    obtain ⟨hc,sc⟩ := b.earlier hk c hl (size_step c a i eq)
    obtain ⟨u⟩ := row_nonempty hk c
    obtain ⟨f,hf⟩ := Weight.reverse_retract c a _ _ (adjoint_self_dual hk)
      (u.edge_retract a (true,i) eq (sc u _))
    exact (hx (r.edge_zero (b.accurate hk) x (known_interior hk c hc) (false,i) he
      (r.label_of_map c f hf))).elim
  exact ⟨i,he⟩

end CatLib.WZW.TypeE8
