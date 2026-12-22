/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 16:02:35 +08:00
-/
module

public import CatLib.Models.WZW.Fields.Torus

/-! # Residue multiplicities of signed weights under Galois stabilizers -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open DynkinType Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace SignedHeight
variable {n : ℕ} (h : Fin n → ℕ)
local notation "J" => Bool × Fin n

def value (j : J) : ℤ := if j.1 then (h j.2 : ℤ) else -(h j.2 : ℤ)

def count (m a : ℕ) : ℕ := ∑ j : J, if value h j ≡ a [ZMOD m] then 1 else 0

theorem count_eq {m a : ℕ} (am : a < m) (b : ∀ j, 0 < h j ∧ h j < m) :
    count h m a = (∑ i, if h i = a then 1 else 0) +
      (∑ i, if h i = m-a then 1 else 0) := by
  have p (i : Fin n) : value h (true,i) ≡ a [ZMOD m] ↔ h i = a := by
    change ((h i : ℤ) % m = (a : ℤ) % m) ↔ _
    rw [Int.emod_eq_of_lt (by omega) (by have := b i; omega),Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  have q (i : Fin n) : value h (false,i) ≡ a [ZMOD m] ↔ h i = m-a := by
    have e : (-(h i : ℤ)) ≡ (m : ℤ) - h i [ZMOD m] := by
      rw [Int.modEq_iff_dvd,show (m : ℤ) - h i - -(h i : ℤ) = m by ring]
    change (-(h i : ℤ)) ≡ a [ZMOD m] ↔ _
    rw [show (-(h i : ℤ) ≡ a [ZMOD m]) ↔ ((m : ℤ) - h i ≡ a [ZMOD m]) from
      ⟨e.symm.trans,e.trans⟩]
    have z := b i
    change ((m : ℤ) - h i) % m = (a : ℤ) % m ↔ _
    rw [Int.emod_eq_of_lt (by have := b i; omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  simp only [count,Fintype.sum_prod_type,Fintype.sum_bool,p,q]

variable {t : DynkinType} {d k : ℕ}

theorem stable (A : ScaledForm t d) (b : Weight t k) (s : (J) → Fin t.rank → ℤ)
    (inj : Function.Injective s)
    (orbit : ∀ (w : t.WeylGroup) (j : J), ∃ u : J,
      t.onLattice w (t.dynkinCoordinates.symm (s j)) = t.dynkinCoordinates.symm (s u))
    {m : ℕ} {v : ℂ} (p : IsPrimitiveRoot v m) (ne : v ≠ 0)
    (phase : ∀ j, t.phase k b (t.dynkinCoordinates.symm (s j)) = v ^ value h j)
    (σ : ℂ ≃+* ℂ) {e : ℕ} (g : σ v = v ^ e)
    (fix : ∀ a : Weight t k, σ (t.character k a.val b) = t.character k a.val b)
    (a : ℕ) : count h m a ≤ count h m (e*a%m) := by
  obtain ⟨w,hw⟩ := A.orbit σ b fix
  choose f hf using orbit w
  have fi : Function.Injective f := by
    intro i j eq
    have y := (hf i).trans ((congrArg (fun l => t.dynkinCoordinates.symm (s l)) eq).trans
      (hf j).symm)
    apply inj
    apply t.dynkinCoordinates.symm.injective
    have r := congrArg (t.onLattice w⁻¹) y
    rwa [← onLattice_mul,← onLattice_mul,inv_mul_cancel,onLattice_one,onLattice_one] at r
  unfold count
  rw [sum_boole,sum_boole]
  apply card_le_card_of_injOn f _ fi.injOn
  intro i hi
  have l := (mem_filter.mp hi).2
  have x := hw (t.dynkinCoordinates.symm (s i))
  rw [hf,phase,phase,map_zpow₀,g,← zpow_natCast,← zpow_mul] at x
  have y : (e : ℤ)*value h i ≡ value h (f i) [ZMOD m] := by
    rw [Int.modEq_iff_dvd,← p.zpow_eq_one_iff_dvd,zpow_sub₀ ne,x,div_self (zpow_ne_zero _ ne)]
  refine mem_filter.mpr ⟨mem_univ _,y.symm.trans ((l.mul_left _).trans ?_)⟩
  rw [Int.natCast_mod,Int.natCast_mul]
  simp [Int.ModEq]

end SignedHeight
end CatLib.WZW
