/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:52:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RegularEvaluations
public import CatLib.FusionCategory.Frobenius.FiniteConfiguration

/-! # Recovering the configuration locus away from all coordinate divisors -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Axis

open Arrangement Arrangement.Diagonal

variable {k K A : Type} [Field k] [Field K] [Algebra k K] [Fintype A]
    {m n : ℕ} {a y : A → Kˣ} {i : Choice A} {S : Subring K}

theorem open_ratios (w : Flag k (values a) i n)
    (root : ∀ d, y d ^ m = a d) (base : w.rooted y ≤ S)
    (inv : ∀ j, ((w.coord y j).val)⁻¹ ∈ S) (b c : A) :
    (a b / a c).val ∈ S := by
  have g : ring k (weight a) i ≤ S := le_trans le_sup_left base
  have sc (d) : algebraMap k K d ∈ S := g ((affine k _ _).algebraMap_mem d)
  have reg : Arrangement.regular a i S := by
    rw [ring,affine_eq] at g
    exact fun h d m => g (Arrangement.chart a _ _ h d m)
  have h := w.coords reg
  have chain (u v) : (a (w.pivot u) / a (w.pivot v)).val ∈ S := by
    rcases le_total u v with le|le
    · exact w.chain h u v le
    have rev (j) : (w.coord (fun d => (a d)⁻¹) j).val ∈ S := by
      rw [Flag.coord,inv_div_inv,← inv_div,Units.val_inv_eq_inv_val,← ratio_power root,← inv_pow]
      exact S.pow_mem (inv j) _
    simpa only [inv_div_inv] using w.chain rev v u le
  have l := S.mul_mem (S.mul_mem (w.units (residue_compatible k a) sc h b)
    (chain (w.tier b) (w.tier c))) (w.unit_inv reg c)
  rwa [← Units.val_mul,← Units.val_mul,Flag.unit,Flag.unit,inv_div,div_mul_div_cancel,
    div_mul_div_cancel] at l

theorem torus_interior {z : Fin n → K} (h : AlgebraicIndependent k z) (hn : (n:k) ≠ 0)
    (sc : ∀ b, algebraMap k K b ∈ S)
    (all : ∀ b c, (units h hn b / units h hn c).val ∈ S) :
    Interior k z S := by
  have sub : ring k (weight (units h hn)) (translationChart n) ≤ S := by
    rw [ring,affine_eq]
    exact Arrangement.generates _ _ sc fun _ _ _ => all _ _
  have a := interior h hn
  exact ⟨sc,fun i => sub (a.coords i),fun i j e => sub (a.inverse _ _ e)⟩

open Filter IntermediateField

variable {F E : Type} [Field F] [Field E] [Algebra F E] [Algebra k E]
    {V : ValuationSubring E} {t : E} {G : Filter (PartialMap K E)}
    {x : Fin n → k} {w : Flag k (values a) i n}

omit [Fintype A] in
theorem rational_base (line : Line k F V t) (one : ∃ d, a d = 1)
    (root : ∀ d, y d ^ m = a d) (g : Generic G)
    {D : Subring K} (fit : ∀ᶠ f in G, Fits F V m x (values (w.coord y)) D f)
    (s : fieldOf k a) :
    ∀ᶠ f in G, f.val s.val ∈ (algebraMap F E).fieldRange := by
  have h : s.val ∈ adjoin k (range (values (w.coord a))) := by
    rw [w.exact_field one]
    exact s.2
  refine g.adjoin_mem (fun _ => (algebraMap F E).fieldRange) (fun c => ?_) ?_ h
  · filter_upwards [fit] with f h
    rw [h.scalar]
    exact line.base c
  rintro _ ⟨j,rfl⟩
  filter_upwards [fit] with f h
  rw [values,Flag.coord,← ratio_power root]
  exact h.rational _

theorem ratios_regular (root : ∀ d, y d ^ m = a d) (g : Generic G)
    (fit : ∀ᶠ f in G, Fits F V m x (values (w.coord y)) (w.rooted y) f)
    (tor : ∀ i, x i ≠ 0) :
    ∀ᶠ f in G, ∀ b c, (a b / a c).val ∈ f.regular V := by
  filter_upwards [fit,g.inverse fit tor] with f h inv
  exact open_ratios w root (fun _ m => PartialMap.mem_regular.mpr ⟨h.le m,h.regular _ m⟩) inv

theorem forms_regular (one : ∃ d, a d = 1)
    (root : ∀ d, y d ^ m = a d) (g : Generic G)
    (fit : ∀ᶠ f in G, Fits F V m x (values (w.coord y)) (w.rooted y) f)
    (tor : ∀ i, x i ≠ 0) :
    ∀ᶠ f in G, ∀ b, V.valuation (f.val (a b).val) = 1 := by
  obtain ⟨d,hd⟩ := one
  filter_upwards [ratios_regular root g fit tor] with f h b
  exact PartialMap.unit_value (by simpa [hd] using h b d)
    (by simpa [hd,Units.val_inv_eq_inv_val] using h d b) (a b).ne_zero

end Axis

end CatLib.Frobenius.External.Companion.Specialization
