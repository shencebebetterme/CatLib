/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:15:35 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Endpoints
public import CatLib.Modular.WZW.TypeE8Layer

/-! # Ordinary E₈ adjoint rows

The new upper shifts share at most one nontrivial phase. All other
possible differences have nonpositive sign and lie strictly outside
the arc, unless they share its final endpoint. At the top level the
folded diagonal supplies the first endpoint.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8192
variable {k : ℕ} (hk : 2 ≤ k)
local notation "L" => Weight E₈ k
local notation "W" => Weight E₈ (k+1)
local notation "N" => E₈.shiftedLevel k

theorem outside_self (a : L) (i : Fin 120) (hl : E₈.level a.val < k) :
    Outside a i (closedLabel a) := by
  have hp := position_positive a i
  have h := position_zero a
  refine ⟨E₈.level a.val + 30,?_,Or.inr ?_,ratio_self a⟩
  · rw [shiftedLevel,dualCoxeter_E₈]
    omega
  unfold gap
  omega

theorem Row.allowed_self {hk : 2 ≤ k} {a : L} (r : Row hk a) (ha : Accurate a) (i : Fin 120) :
    Allowed a i (closedLabel a) (r.diff (closedLabel a)) := by
  rcases a.property.eq_or_lt with e|h
  · exact Or.inl (Or.inl (Or.inr ⟨e,rfl⟩))
  exact Or.inr ⟨outside_self a i h,r.diagonal_nonpos ha h⟩

theorem solved_single (a : L) (b : Before hk a)
    (h : ∀ i, i ∈ newIndices a → i = 0) : Solved hk a := by
  intro r x
  refine arc_row r 0 ?_ x
  intro w hw
  by_cases e : w = closedLabel a
  · rw [e]
    exact r.allowed_self (b.accurate hk) 0
  obtain ⟨i,he⟩ := b.positive hk r w hw e
  by_cases hi : i = 0
  · exact Or.inl (Or.inl (Or.inl (hi ▸ he)))
  have lo : (gap a 0).toNat < gap a i := by
    simpa only [gap,sub_self,Int.toNat_zero,Nat.cast_zero] using
      (sub_pos.mpr (position_lt_top a i hi))
  exact Or.inr ⟨outside_up a 0 w i he lo (gap_lt a i),r.edge_nonpos (b.accurate hk) w
    (b.known hk w i he (fun hn => hi (h i hn))) (true,i) he⟩

private theorem not_twenty_three (a : L) (hc : ¬ ∃ r, a.val = ![r,0,0,0,0,0,0,1]) :
    23 ∉ newIndices a := by
  intro h
  rw [mem_newIndices] at h
  norm_num at h
  refine hc ⟨a.val 0,?_⟩
  ext i
  change Fin 8 at i
  fin_cases i <;> simp <;> omega

private theorem not_nine (a : L) (hf : a.val ≠ ![1,1,0,0,0,0,0,0]) (hi : 9 ∈ newIndices a) :
    a.val 1 ≠ 1 := by
  rw [mem_newIndices] at hi
  norm_num at hi
  intro h
  apply hf
  ext i
  change Fin 8 at i
  fin_cases i <;> simp <;> omega

private theorem new_pair (a : L) (i j : Fin 120)
    (hi : i ∈ newIndices a) (hj : j ∈ newIndices a)
    (hi0 : i ≠ 0) (hj0 : j ≠ 0) (hne : i ≠ j)
    (h₁ : 23 ∉ newIndices a) (h₂ : 9 ∈ newIndices a → a.val 1 ≠ 1) :
    Twin a i j := by
  have big (m : Fin 120) (hm : m ∈ newIndices a) : m ≠ 23 ∧ (m = 9 → a.val 1 ≠ 1) :=
    ⟨fun he => h₁ (he ▸ hm),fun he => h₂ (he ▸ hm)⟩
  have bi := big i hi
  have bj := big j hj
  rw [mem_newIndices] at hi hj
  have e : (i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 6) := by grind (splits := 36) only
  refine Or.inl ⟨e,a.val 0,?_⟩
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at hi hj
  all_goals ext u; change Fin 8 at u; fin_cases u <;> simp <;> omega

private theorem at_endpoint (a : L) (i j : Fin 120) (hi : i ∈ newIndices a)
    (hi0 : i ≠ 0) (hi9 : i.val ≤ 9) (hj0 : j ≠ 0) (hne : i ≠ j)
    (hj : ∀ q, 0 ≤ a.degree q + eps j q) (h : position a.val i ≤ position a.val j)
    (h₂ : 9 ∈ newIndices a → a.val 1 ≠ 1) :
    Twin a i j := by
  rcases position_dichotomy a i hi hi0 hi9 j hj hj0 h with e | ⟨rfl,rfl,h2⟩ |
    ⟨rfl,rfl,h1⟩ | ⟨rfl,rfl,h1,h2⟩
  · contradiction
  · refine Or.inl ⟨Or.inl ⟨rfl,rfl⟩,a.val 0,?_⟩
    rw [mem_newIndices] at hi
    norm_num at hi
    ext q
    change Fin 8 at q
    fin_cases q <;> simp <;> omega
  · refine Or.inl ⟨Or.inr ⟨rfl,rfl⟩,a.val 0,?_⟩
    rw [mem_newIndices] at hi
    norm_num at hi
    ext q
    change Fin 8 at q
    fin_cases q <;> simp <;> omega
  refine Or.inr ⟨rfl,rfl,?_⟩
  have hn := h₂ hi
  rw [mem_newIndices] at hi
  norm_num at hi
  ext q
  change Fin 8 at q
  fin_cases q <;> simp <;> omega

theorem regular (a : L) (b : Before hk a)
    (hc : ¬ ∃ r, a.val = ![r,0,0,0,0,0,0,1]) (hf : a.val ≠ ![1,1,0,0,0,0,0,0]) :
    Solved hk a := by
  by_cases h : ∀ i, i ∈ newIndices a → i = 0
  · exact solved_single hk a b h
  push Not at h
  obtain ⟨i,hi,hi0⟩ := h
  have h₁ := not_twenty_three a hc
  have h₂ := not_nine a hf
  have hi9 : i.val ≤ 9 := by
    rcases newIndices_bound a i hi with h|h|rfl
    · omega
    · omega
    contradiction
  intro r x
  refine arc_row r i ?_ x
  intro w hw
  by_cases e : w = closedLabel a
  · rw [e]
    exact r.allowed_self (b.accurate hk) i
  obtain ⟨j,he⟩ := b.positive hk r w hw e
  by_cases hj : j = 0
  · exact Or.inl (Or.inl (Or.inl (hj ▸ he)))
  by_cases hji : i = j
  · exact Or.inl (Or.inr (Or.inl (by rw [Main,ite_eq_right hi0,hji]; exact he)))
  by_cases hn : j ∈ newIndices a
  · exact Or.inl (Or.inr (Or.inr ⟨j,new_pair a i j hi hn hi0 hj hji h₁ h₂,he⟩))
  rcases lt_or_ge (position a.val j) (position a.val i) with lt|ge
  · have hg := gap_nonneg a i
    have lo : (gap a i).toNat < gap a j := by unfold gap at *; omega
    exact Or.inr ⟨outside_up a i w j he lo (gap_lt a j),
      r.edge_nonpos (b.accurate hk) w (b.known hk w j he hn) (true,j) he⟩
  refine Or.inl (Or.inr (Or.inr ⟨j,at_endpoint a i j hi hi0 hi9 hj hji ?_ ge h₂,he⟩))
  intro q
  have h : (w.val q : ℤ) = a.degree q + eps j q := congrFun he q
  omega

end CatLib.WZW.TypeE8
