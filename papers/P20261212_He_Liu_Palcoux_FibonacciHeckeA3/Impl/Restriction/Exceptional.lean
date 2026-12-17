/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Dimension
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Profiles
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Factor

/-! # The exceptional second row of Proposition 10.1

We recover the restriction multiplicities at the exceptional vacuum vector.
The three pivot rows and dominance determine the full profile. In particular
the dimension list is derived without an assumption about the based ring.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeCenter
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
attribute [local instance] centerRigid fusionCategory_center

variable {C : Type*} [Category* C] [FusionCategory ℂ C] (h : HeckeCenter C)
local notation "Rib" => ribbonCenterOfSpherical ℂ h.p h.spherical
local notation "S" => sphericalS h.p h.spherical
local notation "u" => fusionUnitClass (C := C) ℂ

namespace Exceptional

def a : Fin 29 → ℤ :=
  ![0,2,2,1,0,3,3,3,3,1,2,1,2,1,2,0,3,0,3,1,1,1,1,1,1,1,1,1,1]

def b : Fin 29 → ℤ :=
  ![0,0,-1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

def c : Fin 29 → ℤ :=
  ![0,2,2,1,0,1,1,1,1,0,1,0,1,0,1,1,2,1,2,1,1,1,1,1,1,1,1,1,1]

def m := candidate 2 1

private def scale (n : ℤ) (x : ℤ × ℤ) := (n * x.1, n * x.2)

private theorem relation (j : Fin 29) (k : Fin 7) (hk : m (twistOne k) ≠ 0) :
    scaledS j k = m j * scaledS 0 k + a j * scaledS 9 k +
      b j * scaledS 4 k + c j * scaledS 15 k := by
  have cert : ∀ i l, m (twistOne l) ≠ 0 →
      scaledSKey i l = scale (m i) (scaledSKey 0 l) + scale (a i) (scaledSKey 9 l) +
        scale (b i) (scaledSKey 4 l) + scale (c i) (scaledSKey 15 l) := by decide +kernel
  unfold scaledS
  rw [cert j k hk]
  simp only [Prod.fst_add, Prod.snd_add, scale]
  push_cast
  ring

private theorem span (hm : h.m = Exceptional.m) (j : Fin 29) (i : SimpleClass C) :
    (coeff (h.e j) i : ℤ) = (Exceptional.m j : ℤ) * coeff (h.e 0) i +
      a j * coeff (h.e 9) i + b j * coeff (h.e 4) i + c j * coeff (h.e 15) i := by
  let := SimpleClass.fintype ℂ C
  let := Fintype.ofEquiv (Fin 29) h.e
  let d (x : Fin 29) (l : SimpleClass (Center C)) : ℂ := if h.e x = l then 1 else 0
  let w := fun l => d j l - (Exceptional.m j * d 0 l + a j * d 9 l + b j * d 4 l + c j * d 15 l)
  have aux (f : SimpleClass (Center C) → ℂ) : ∑ l, w l * f l =
      f (h.e j) - (Exceptional.m j * f (h.e 0) + a j * f (h.e 9) +
        b j * f (h.e 4) + c j * f (h.e 15)) := by
    simp [w, d, sub_mul, add_mul, ite_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  have q : ∑ l, w l * (coeff l i : ℂ) = 0 := by
    apply column_relation h.p h.spherical Rib (centerBraidingTwist_induced h.p)
    intro l hl
    rw [aux (fun b => centerNormalizedS h.p Rib b l), sub_eq_zero]
    obtain ⟨x,rfl⟩ := h.e.surjective l
    have ne : Exceptional.m x ≠ 0 := hm ▸ (show h.m x ≠ 0 from hl)
    obtain ⟨k, rfl⟩ := (show ∀ x, Exceptional.m x ≠ 0 → ∃ k, twistOne k = x by decide) x ne
    change S (h.e j) (h.e (twistOne k)) = Exceptional.m j * S (h.e 0) (h.e (twistOne k)) +
      a j * S (h.e 9) (h.e (twistOne k)) + b j * S (h.e 4) (h.e (twistOne k)) +
        c j * S (h.e 15) (h.e (twistOne k))
    simp only [h.entry, relation j k ne, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_intCast, Complex.ofReal_natCast]
    ring
  rw [aux (fun l => (coeff l i : ℂ)), sub_eq_zero] at q
  exact_mod_cast q

/-- Restriction matrix in the numbering of the exceptional profile. -/
def table (j : Fin 29) (i : Fin 7) : ℤ :=
  (if i = 0 then (Exceptional.m j : ℤ) else 0) + a j * pivotR i +
    b j * pivotS i + c j * pivotT i

theorem table_dims (i : Fin 7) :
    ∑ j, scaledS j 0 * (table j i : ℝ) = 60 * Row.r2.dim i := by
  have cert : ∀ n : Fin 7,
      (∑ j, (scaledSKey j 0).1 * table j n) = 60 * (Row.r2.a n : ℤ) ∧
      (∑ j, (scaledSKey j 0).2 * table j n) = 60 * (Row.r2.b n : ℤ) := by decide +kernel
  calc
    _ = ((∑ j, (scaledSKey j 0).1 * table j i : ℤ) : ℝ) +
        ((∑ j, (scaledSKey j 0).2 * table j i : ℤ) : ℝ) * φ := by
      simp only [scaledS, Int.cast_sum, Int.cast_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [(cert i).1,(cert i).2,Row.dim]; push_cast; ring

end Exceptional

open Exceptional

/-- All columns of the exceptional restriction matrix, up to a numbering
of the simples of the base category. -/
theorem exceptional_columns (hm : h.m = candidate 2 1) :
    ∃ e : Fin 7 ≃ SimpleClass C, e 0 = u ∧
      ∀ j i, (coeff (h.e j) (e i) : ℤ) = Exceptional.table j i := by
  let := SimpleClass.fintype ℂ C
  have card : Fintype.card (SimpleClass C) = 7 := by
    rw [← Nat.card_eq_fintype_card, h.rank, hm]
    decide +kernel
  have zero (i : Fin 3) : coeff (h.e (sixLabel i)) u = 0 := by
    change h.m (sixLabel i) = 0
    rw [hm]
    revert i
    decide
  have gram (i j : Fin 3) :
      ∑ l, coeff (h.e (sixLabel i)) l * coeff (h.e (sixLabel j)) l = exceptionalGram i j := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u), zero i,zero_mul,add_zero]
    apply Nat.cast_injective (R := ℝ)
    have q := h.residual (sixLabel i) (sixLabel j)
    rw [hm,exceptional_pivot_gram,nonunitHomRank_eq] at q
    exact q
  have uu (i : SimpleClass C) : coeff (h.e 0) i = if i = u then 1 else 0 := by
    rw [h.unit]
    let q := (Center.forget C).mapIso (fusionUnitClassRepIso ℂ) ≪≫
      (fusionUnitClassRepIso ℂ).symm
    exact (Linear.homCongr ℂ (Iso.refl i.rep) q).finrank_eq.trans (simpleClass_hom_finrank ℂ _ _)
  have dom (i : SimpleClass C) (hi : i ≠ u) (hr : coeff (h.e 9) i = 0) :
      0 < coeff (h.e 15) i := by
    by_contra! hn
    have ht := Nat.eq_zero_of_le_zero hn
    have hs := Exceptional.span h hm 2 i
    rw [hr,ht,uu,ite_eq_right hi] at hs
    change (coeff (h.e 2) i : ℤ) = 2 * (0 : ℕ) + 2 * (0 : ℕ) +
      (-1) * coeff (h.e 4) i + 2 * (0 : ℕ) at hs
    have f : coeff (h.e 4) i = 0 := by omega
    obtain ⟨j,hj⟩ := h.dominant i
    change 0 < coeff (h.e j) i at hj
    have q := Exceptional.span h hm j i
    simp only [hr,ht,f,uu,ite_eq_right hi,Nat.cast_zero,mul_zero,add_zero] at q
    omega
  obtain ⟨e,unit,pr,ps,pt⟩ := Exceptional.factor u card
    (coeff (h.e 9)) (coeff (h.e 4)) (coeff (h.e 15)) ⟨zero 0,zero 1,zero 2⟩ dom
    (gram 0 0) (gram 0 1) (gram 0 2) (gram 1 1) (gram 1 2) (gram 2 2)
  refine ⟨e,unit,fun j i => ?_⟩
  rw [Exceptional.span h hm, pr, ps, pt, uu, ← unit, e.injective.eq_iff, Exceptional.table]
  split <;> simp

/-- The simple dimensions in the row of module rank two. -/
theorem exceptional_dims (hm : h.m = candidate 2 1) :
    ∃ e : Fin 7 ≃ SimpleClass C, e 0 = u ∧ Row.r2.Realizes e := by
  obtain ⟨e,unit,cols⟩ := h.exceptional_columns hm
  refine ⟨e,unit,fun i => ?_⟩
  apply mul_left_cancel₀ (by norm_num : (60 : ℝ) ≠ 0)
  rw [← h.restricted_dim, ← Exceptional.table_dims]
  simp_rw [← cols,Int.cast_natCast]
  rfl

end CatLib.MoritaClassification.HeckeCenter
