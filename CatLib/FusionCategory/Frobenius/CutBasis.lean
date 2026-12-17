/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:20:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutMiddle
public import CatLib.FusionCategory.Frobenius.SubquotientBasis
import all CatLib.NumberTheory.UltrametricDeterminant

/-! # Orthonormal coordinates on a subquotient of the cut

Both the actual and reference norm are restricted to the same
subobject and pushed down through the same quotient. Their comparison
is unchanged, and yields a dimension times a uniform logarithmic bound
on their determinant difference.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.CutInduced
open CategoryTheory MonoidalCategory Limits Module
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    {S T U V L R Y Z : C} {w : AbsoluteValue k ℝ≥0}
    {u : S ⟶ U} {v : T ⟶ V} {a : S ⟶ L} {b : T ⟶ R}
    {n n₀ : (Y ⟶ U ⊗ V) → ℝ≥0} {m m₀ : (Y ⟶ L ⊗ R) → ℝ≥0}

theorem compare (h : CutInduced u v a b n m) (h₀ : CutInduced u v a b n₀ m₀)
    {c : ℝ≥0} (hle : ∀ x, n x ≤ n₀ x * c) (x : Y ⟶ L ⊗ R) : m x ≤ m₀ x * c := by
  obtain ⟨z, rfl, hz⟩ := h₀.2 x
  exact (h.1 z).trans ((hle _).trans (mul_le_mul_left hz _))

theorem basis (hc : HasSphericalCompleteness w) (hr : Function.Surjective w)
    (hn : UltrametricNormLaws w n)
    (u : S ⟶ U) (v : T ⟶ V) (a : S ⟶ L) (b : T ⟶ R)
    [IsSplitMono u] [IsSplitMono v] [IsSplitEpi a] [IsSplitEpi b] (e : Z ≅ L ⊗ R) :
    ∃ d : Basis (Fin (finrank k (Y ⟶ Z))) k (Y ⟶ Z),
      CutInduced u v a b n (fun z => coordSupNorm (realAbv w) d (z ≫ e.inv)) := by
  let i := u ⊗ₘ v
  let q := (a ⊗ₘ b) ≫ e.inv
  have hi : i ≫ (retraction u ⊗ₘ retraction v) = 𝟙 _ := by
    simp [i, tensorHom_comp_tensorHom]
  have hq : (e.hom ≫ (section_ a ⊗ₘ section_ b)) ≫ q = 𝟙 _ := by
    unfold q
    rw [Category.assoc, ← Category.assoc (section_ a ⊗ₘ section_ b), tensorHom_comp_tensorHom,
      IsSplitEpi.id, IsSplitEpi.id, id_tensorHom_id, Category.id_comp, Iso.hom_inv_id]
  let : Mono i := (IsSplitMono.mk' ⟨_, hi⟩).mono
  have h : UltrametricNormLaws w (fun z : Y ⟶ S ⊗ T => n (z ≫ i)) := by
    constructor
    · exact fun x hx => hn.pos _ fun he => hx ((cancel_mono i).mp (by simpa using he))
    · intro c x
      rw [Linear.smul_comp, hn.scalar]
    · intro x y
      rw [Preadditive.add_comp]
      exact hn.add _ _
  have hp : Function.Surjective (Linear.rightComp k Y q) := by
    intro x
    refine ⟨x ≫ e.hom ≫ (section_ a ⊗ₘ section_ b), ?_⟩
    rw [Linear.rightComp_apply, Category.assoc, hq, Category.comp_id]
  obtain ⟨d, hd, hl⟩ := h.quotient_basis hc (fun _ => hr _) _ hp
  refine ⟨d, fun z => ?_, fun x => ?_⟩
  · dsimp only
    rw [Category.assoc]
    exact hd z
  · obtain ⟨z, hz, hle⟩ := hl (x ≫ e.inv)
    refine ⟨z, (cancel_mono e.inv).mp ?_, hle⟩
    rw [Category.assoc]
    exact hz

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {e : Z ≅ L ⊗ R}
    {d d₀ : Basis κ k (Y ⟶ Z)}

theorem width (hw : IsNonarchimedean w)
    (h : CutInduced u v a b n (fun z => coordSupNorm (realAbv w) d (z ≫ e.inv)))
    (h₀ : CutInduced u v a b n₀ (fun z => coordSupNorm (realAbv w) d₀ (z ≫ e.inv)))
    {c : ℝ≥0} (hc : 0 < c) (hle : ∀ x, n x ≤ n₀ x ∧ n₀ x ≤ n x * c) :
    0 ≤ detValue (realAbv w) d d₀ ∧
      detValue (realAbv w) d d₀ ≤ Real.log c * Fintype.card κ := by
  have hv := realAbv_nonarchimedean hw
  refine ⟨detValue_nonneg _ hv d d₀ ?_, ?_⟩
  · intro x
    simpa only [Category.assoc, e.hom_inv_id, Category.comp_id, mul_one] using
      h.compare h₀ (c := 1) (fun y => ((hle y).1.trans_eq (mul_one _).symm)) (x ≫ e.hom)
  · have hh (x : Y ⟶ Z) : (coordSupNorm (realAbv w) d₀ x : ℝ) ≤
        Real.exp (Real.log c) * coordSupNorm (realAbv w) d x := by
      rw [Real.exp_log (NNReal.coe_pos.mpr hc), mul_comm]
      have hx := h₀.compare h (fun y => (hle y).2) (x ≫ e.hom)
      simp only [Category.assoc, e.hom_inv_id, Category.comp_id] at hx
      exact_mod_cast hx
    simpa using detValue_le_of_coordSupNorm_le _ hv d₀ d d₀ _ hh

end CatLib.Frobenius.CutInduced
