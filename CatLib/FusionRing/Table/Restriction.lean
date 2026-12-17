/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 09:46:18 +08:00
-/
module

public import CatLib.FusionRing.Table.Subrings
public import CatLib.FusionRing.Table.DimensionCharacter

/-! # Restricting fusion tables and dimension characters to closed label sets -/

@[expose] public section
namespace CatLib.FusionTable
variable {n m : ℕ} (t : FusionTable n) (e : Fin m ↪ Fin n)

/-- Structure constants on an ordered subset of the labels. -/
def restrict : FusionTable m := fun i j k => t (e i) (e j) (e k)

private theorem sum_on_image {A : Type*} [AddCommMonoid A] (f : Fin n → A)
    (h : ∀ a, a ∉ Finset.univ.map e → f a = 0) : ∑ i, f (e i) = ∑ a, f a := by
  rw [← Finset.sum_map]
  exact Finset.sum_subset (Finset.subset_univ _) fun a _ => h a

variable {t e} {u : Fin n} {d : Fin n → Fin n}

/-- A closed, unit-preserving and dual-preserving numbering inherits the based-ring laws. -/
theorem Laws.restrict (h : t.Laws u d) (closed : t.Closed u d (Finset.univ.map e))
    {v : Fin m} {du : Fin m → Fin m} (hv : e v = u) (hd : ∀ i, e (du i) = d (e i)) :
    (t.restrict e).Laws v du := by
  have mem (i : Fin m) : e i ∈ Finset.univ.map e := Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have vanish (i j a) (ha : a ∉ Finset.univ.map e) : t (e i) (e j) a = 0 := by
    by_contra hn
    exact ha (closed.2.2 _ (mem i) _ (mem j) _ hn)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [FusionTable.restrict, hv, h.leftUnit]
  · simp [FusionTable.restrict, hv, h.rightUnit]
  · intro i
    apply e.injective
    rw [hd, hd, h.dual_involutive]
  · intro i j
    simp [FusionTable.restrict, hv, h.coeff_unit, ← hd]
  · intro i j k
    simpa only [FusionTable.restrict, hd] using h.dual_mul (e i) (e j) (e k)
  · intro i j k l
    change (∑ a, t (e i) (e j) (e a) * t (e a) (e k) (e l)) = _
    rw [sum_on_image e (fun a => t (e i) (e j) a * t a (e k) (e l))
      (fun a ha => by simp [vanish i j a ha]), h.assoc]
    exact (sum_on_image e (fun a => t (e j) (e k) a * t (e i) a (e l))
      (fun a ha => by simp [vanish j k a ha])).symm

/-- A positive dimension character restricts to the same values on a closed fusion table. -/
theorem DimensionCharacter.restrict {w : Fin n → ℝ} (h : t.DimensionCharacter w)
    (closed : t.Closed u d (Finset.univ.map e)) : (t.restrict e).DimensionCharacter (w ∘ e) where
  positive i := h.positive (e i)
  map_mul i j := by
    rw [Function.comp_apply, Function.comp_apply, h.map_mul]
    symm
    apply sum_on_image e (fun a => (t (e i) (e j) a : ℝ) * w a)
    intro a ha
    have hzero : t (e i) (e j) a = 0 := by
      by_contra hn
      exact ha (closed.2.2 _ (by simp) _ (by simp) _ hn)
    simp [hzero]

end CatLib.FusionTable
