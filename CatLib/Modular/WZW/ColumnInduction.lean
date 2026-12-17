/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:23:25 +08:00
-/
module

public import CatLib.Modular.WZW.ProbeComparison
public import CatLib.Modular.WZW.AdditiveGenerators

/-! # Induction by adding single boxes

When all comarks are one, any fundamental column can be added by passing
through the shorter columns. Every intermediate weight stays in the alcove.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open Finset
set_option backward.isDefEq.respectTransparency false
variable {t : DynkinType} {k : ℕ}

def columnStep {n : ℕ} (j : Fin n) (i : Fin n) : ℤ :=
  (if j = i then 1 else 0) - (if j.val = i.val+1 then 1 else 0)

theorem column_induction (hc : ∀ i, t.comark i = 1)
    {P : Weight t k → Prop} (h0 : P (Weight.vacuum t k))
    (hs : ∀ (a b : Weight t k) (i : Fin t.rank), b.degree = a.degree + columnStep i → P a → P b)
    (x : Weight t k) : P x := by
  refine (Weight.fundamental_generates t k).induction h0 ?_ x
  rintro ⟨i,hi⟩ a b e ha
  change Pi.single i 1 + a.val = b.val at e
  have h : 1 + t.level a.val ≤ k := by
    have le := b.property
    rwa [← e, level_add, level_single, hc] at le
  let c (j : Fin t.rank) : Weight t k :=
    ⟨Pi.single j 1 + a.val, by rw [level_add, level_single, hc]; exact h⟩
  have step (m : ℕ) (hm : m < t.rank) : P (c ⟨m,hm⟩) := by
    induction m with
    | zero =>
      refine hs a _ ⟨0,hm⟩ ?_ ha
      ext i
      change ((((Pi.single (⟨0,hm⟩ : Fin t.rank) 1 : Fin t.rank → ℕ) i + a.val i : ℕ) : ℤ)) =
        (a.val i : ℤ) + columnStep ⟨0,hm⟩ i
      simp [columnStep, Pi.single_apply, eq_comm, add_comm]
    | succ m ih =>
      have hm' : m < t.rank := by omega
      refine hs _ _ ⟨m+1,hm⟩ ?_ (ih hm')
      ext i
      change (((Pi.single (⟨m+1,hm⟩ : Fin t.rank) 1 : Fin t.rank → ℕ) i + a.val i : ℕ) : ℤ) =
        (((Pi.single (⟨m,hm'⟩ : Fin t.rank) 1 : Fin t.rank → ℕ) i + a.val i : ℕ) : ℤ) + columnStep ⟨m+1,hm⟩ i
      simp only [columnStep, Pi.single_apply, Fin.ext_iff]
      split_ifs <;> omega
  rw [show b = c i by exact Subtype.ext e.symm]
  exact step i.val i.isLt

theorem dimension_of_column_ratios (h : t.LongestAction k) (hc : ∀ i, t.comark i = 1)
    (hs : ∀ (a b : Weight t k) (i : Fin t.rank), b.degree = a.degree + columnStep i →
      (a.qdim : ℂ) * t.probeValue k b.integrableModule 0 =
        t.probeValue k a.integrableModule 0 * (b.qdim : ℂ))
    (x : Weight t k) : h.dimension x = (x.qdim : ℂ) := by
  refine column_induction hc (P := fun a => h.dimension a = (a.qdim : ℂ))
    (h.minuscule_dimension _ (by intro i; simp)) ?_ x
  intro a b i e ha
  have eq := hs a b i e
  rw [probeValue_dimension h, probeValue_dimension h, ha] at eq
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr a.qdim_pos.ne') eq

end CatLib.WZW.DynkinType
