/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:24:48 +08:00
-/
module

public import CatLib.BraidGroup.Configuration.Stretch

/-! # Reducing a local motion to a permutation braid

Any motion along which one ordering of the real parts remains admissible can be
continued to the standard configuration in that order. The resulting path class
is independent of the motion. This gives the geometric multiplication rule.
-/

@[expose] public section

open Equiv Function Filter Topology MulOpposite
open Path.Homotopic.Quotient renaming mk → pathClass
open scoped unitInterval

namespace CatLib.PlaneConfiguration

noncomputable section

variable {n : ℕ} {x y : Unordered n} {p q : Perm (Fin n)}

private theorem strict_mix (t : I) {a b c d : ℝ} (ha : a < b) (hb : c < d) :
    (1 - (t : ℝ)) * a + (t : ℝ) * c < (1 - (t : ℝ)) * b + (t : ℝ) * d := by
  rcases lt_or_eq_of_le t.property.2 with h|h
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ha (sub_pos.mpr h))
      (mul_le_mul_of_nonneg_left hb.le t.property.1)
  · simpa [h]

theorem Refines.seg {a b : Fin n → ℂ} (h : Refines a b p) (s : I) :
    Refines a (seg a (b ∘ p) s) 1 := by
  constructor
  · intro i j hi
    simp only [PlaneConfiguration.seg, Complex.add_re, Complex.smul_re, smul_eq_mul]
    exact strict_mix s hi (h.1 i j hi)
  · intro i j hi
    simp only [PlaneConfiguration.seg, Complex.add_im, Complex.smul_im, smul_eq_mul]
    exact strict_mix s hi (h.2 i j hi)

theorem Refines.injective {a b : Fin n → ℂ} (h : Refines a b 1) (ha : Injective a) :
    Injective b := by
  intro i j he
  have er := congrArg Complex.re he
  have ei := congrArg Complex.im he
  apply ha
  exact Complex.ext
    (le_antisymm (le_of_not_gt fun l => (h.1 j i l).ne er.symm)
      (le_of_not_gt fun l => (h.1 i j l).ne er))
    (le_antisymm (le_of_not_gt fun l => (h.2 j i l).ne ei.symm)
      (le_of_not_gt fun l => (h.2 i j l).ne ei))

def localPath (h : Refines x.val y.val p) : Path x y where
  toFun s := project (seg x.val (y.val ∘ p) s)
  continuous_toFun := continuous_project
    (continuous_seg continuous_const continuous_const continuous_id)
      fun s => (h.seg s).injective (unordered_injective x)
  source' := by simp
  target' := by simp

lemma admissible_triangle (γ : Path x y) (f : I → Fin n → ℂ) (hc : Continuous f)
    (hi : ∀ s, Injective (f s)) (he : ∀ s, project (f s) = γ s)
    (h0 : f 0 = x.val) (h1 : f 1 = y.val ∘ p)
    (ha : ∀ s, Admits (f s) (q * p)) (hx : Admits x.val (q * p)) (hy : Admits y.val q) :
    (pathClass γ).trans (pathClass (stretch y hy)) = pathClass (stretch x hx) := by
  apply triangle γ _ _ (fun w => project (seg (f w.1) ((base n).val ∘ ⇑(q * p)) w.2))
  · exact continuous_project
      (continuous_seg (hc.comp continuous_fst) continuous_const continuous_snd)
      fun w => stretch_injective (hi w.1) (ha w.1) w.2
  · intro s; simpa using he s
  · intro t
    rw [h1,stretch_apply]
    exact project_comp (stretch_injective (unordered_injective y) hy t) p
  · intro s; simp only [seg_one,project_perm]
  · intro t; rw [h0,stretch_apply]

lemma local_triangle (h : Refines x.val y.val p) (hy : Admits y.val q) :
    (pathClass (localPath h)).trans (pathClass (stretch y hy)) =
      pathClass (stretch x (h.admits hy)) := by
  exact admissible_triangle _ (seg x.val (y.val ∘ p))
    (continuous_seg continuous_const continuous_const continuous_id)
    (fun s => (h.seg s).injective (unordered_injective x)) (fun _ => rfl)
    (seg_zero _ _) (seg_one _ _) (fun s => (h.admits hy).seg
      (fun _ _ hij => hy (i := p _) (j := p _) hij) s) _ _

/-- Multiplication of loops reads the left factor first. -/
abbrev Loops (n : ℕ) := (FundamentalGroup (Unordered n) (base n))ᵐᵒᵖ

def loop (p : Path (base n) (base n)) : Loops n :=
  op (FundamentalGroup.fromPath (pathClass p))

def arc (h : Admits x.val p) : Loops n :=
  loop ((stretch x (admits_one x)).symm.trans (stretch x h))

@[simp] theorem arc_one (x : Unordered n) : arc (admits_one x) = 1 := by
  exact congrArg (fun f => op (FundamentalGroup.fromPath f))
    (Path.Homotopic.Quotient.symm_trans (pathClass (stretch x (admits_one x))))

lemma arc_mul (h : Refines x.val y.val p) (hy : Admits y.val q) :
    arc (h.admits hy) = arc h.admits_self * arc hy := by
  have e : (pathClass (localPath h)).trans (pathClass (stretch y (admits_one y))) =
      pathClass (stretch x h.admits_self) := by
    simpa using local_triangle h (admits_one y)
  apply congrArg (fun f => op (FundamentalGroup.fromPath f))
    (a₁ := (pathClass (stretch x (admits_one x))).symm.trans
      (pathClass (stretch x (h.admits hy))))
    (a₂ := ((pathClass (stretch x (admits_one x))).symm.trans
      (pathClass (stretch x h.admits_self))).trans
      ((pathClass (stretch y (admits_one y))).symm.trans (pathClass (stretch y hy))))
  rw [← local_triangle h hy, ← e]
  simp [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc _ (pathClass (stretch y (admits_one y))).symm,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

/-- The vertical configuration is incident with every chamber. -/
def vertical (n : ℕ) : Unordered n where
  val i := ⟨0, i.val⟩
  property := by
    intro i j hij
    exact key_lt_iff.mpr (Or.inr ⟨rfl,show (i.val : ℝ) < j.val from by exact_mod_cast hij⟩)

lemma admits_vertical (p : Perm (Fin n)) : Admits (vertical n).val p :=
  fun _ _ _ => le_rfl

private lemma seg_injective (x : Unordered n) (t : I) :
    Injective (seg (vertical n).val x.val t) := by
  suffices ∀ i j, i < j → seg (vertical n).val x.val t i ≠ seg (vertical n).val x.val t j by
    intro i j h
    exact le_antisymm (le_of_not_gt fun e => this j i e h.symm)
      (le_of_not_gt fun e => this i j e h)
  intro i j hij he
  rcases ordered_pair x hij with hx | ⟨_,hx⟩
  · rcases eq_or_ne t 0 with rfl | ht
    · rw [seg_zero] at he
      exact hij.ne (unordered_injective _ he)
    have h : (0 : ℝ) < t := lt_of_le_of_ne t.property.1 (fun e => ht (Subtype.ext e.symm))
    have d := congrArg Complex.re he
    simp only [seg, Complex.add_re, Complex.smul_re, smul_eq_mul] at d
    exact (mul_lt_mul_of_pos_left hx h).ne (add_left_cancel d)
  · have d := congrArg Complex.im he
    simp only [seg, Complex.add_im, Complex.smul_im, smul_eq_mul] at d
    exact (strict_mix t (show ((vertical n).val i).im < ((vertical n).val j).im
      from by simpa [vertical] using hij) hx).ne d

def geometric (p : Perm (Fin n)) := arc (x := vertical n) (admits_vertical p⁻¹)

theorem arc_eq (h : Admits x.val p) : arc h = geometric p⁻¹ := by
  let γ : Path (vertical n) x :=
    ⟨⟨fun s => project (seg (vertical n).val x.val s),
      continuous_project (continuous_seg continuous_const continuous_const continuous_id)
        (seg_injective x)⟩, by simp, by simp⟩
  have tr {q : Perm (Fin n)} (hq : Admits x.val q) :
      (pathClass γ).trans (pathClass (stretch x hq)) = pathClass (stretch (vertical n)
        (admits_vertical q)) := by
    have := admissible_triangle (p := 1) γ (seg (vertical n).val x.val)
      (continuous_seg continuous_const continuous_const continuous_id) (seg_injective x)
      (fun _ => rfl) (seg_zero _ _) (seg_one _ _)
      (fun s => (admits_vertical _).seg (by simpa using hq) s) (admits_vertical _) hq
    simpa using this
  change arc h = (fun q => arc (x := vertical n) (admits_vertical q)) (p⁻¹)⁻¹
  rw [inv_inv]
  apply congrArg (fun f => op (FundamentalGroup.fromPath f))
    (a₁ := (pathClass (stretch x (admits_one x))).symm.trans (pathClass (stretch x h)))
    (a₂ := (pathClass (stretch (vertical n) (admits_vertical 1))).symm.trans
      (pathClass (stretch (vertical n) (admits_vertical p))))
  have cancel : (pathClass (stretch (vertical n) (admits_vertical 1))).symm.trans
      (pathClass γ) = (pathClass (stretch x (admits_one x))).symm := by
    let a := pathClass (stretch x (admits_one x))
    calc
      _ = ((pathClass (stretch (vertical n) (admits_vertical 1))).symm.trans
          (pathClass γ)).trans (a.trans a.symm) := by
            rw [Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
      _ = _ := by
        rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc
            (pathClass γ), tr (admits_one x), ← Path.Homotopic.Quotient.trans_assoc,
          Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  rw [← tr h, ← Path.Homotopic.Quotient.trans_assoc, cancel]

end
end CatLib.PlaneConfiguration
