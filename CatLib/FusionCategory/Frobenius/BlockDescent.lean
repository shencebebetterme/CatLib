/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:20:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FrameTensor

/-! # Word norms from block frames and lifted maps

The changing word lengths in Proposition 6.1 of Hexagon 2612.01644v2
enter only through the transition entries and the images of integral
maps. Bending a map and postcomposing by a lifted isomorphism preserve
the resulting norm exactly.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter Limits
open scoped NNReal
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    {I : Type*} {F : I → C} {Word : C → Prop} {p : PivotalStructure C}
    {v : AbsoluteValue k ℝ≥0} {A B D : C}

/-- Supply only the fixed tensor tables, the two transition estimates
and the estimates on lifted integral morphisms. -/
def WordFrame.coordinates (t : WordFrame Word F p v) (s : WordMoves Word) (split : ∀ i j, BlockFrame F (F i ⊗ F j))
    (R : ℝ≥0)
    (table : ∀ {i j l m : I} (x : F i ⟶ F j) (y : F l ⟶ F m) r u,
      t.q ((split i l).entry (split j m) (x ⊗ₘ y) r u) ≤ R * (t.q x * t.q y))
    (col : ∀ {U V} (hu : Word U) (hv : Word V) a i j r,
      t.q ((t.frame (s.tensor hu hv)).ι a ≫ ((t.frame hu).π i ⊗ₘ (t.frame hv).π j) ≫
        (split ((t.frame hu).label i) ((t.frame hv).label j)).π r) ≤ R)
    (row : ∀ {U V} (hu : Word U) (hv : Word V) a i j r,
      t.q ((split ((t.frame hu).label i) ((t.frame hv).label j)).ι r ≫
        ((t.frame hu).ι i ⊗ₘ (t.frame hv).ι j) ≫ (t.frame (s.tensor hu hv)).π a) ≤ R)
    (good : ∀ {U V} {f : U ⟶ V}, s.good f → t.b f ≤ R)
    (cup : ∀ {U}, Word U → s.good (η_ U (Uᘁ)))
    (eval : ∀ {U}, Word U → s.good (ε_ U (Uᘁ)))
    (leftInv : ∀ {U}, Word U → s.good (λ_ U).inv)
    (right : ∀ {U}, Word U → s.good (ρ_ U).hom)
    (rightInv : ∀ {U}, Word U → s.good (ρ_ U).inv)
    (cap : ∀ {U}, Word U → s.good (pivotalCap p U)) : WordCoordinates s p v :=
  t.toWordCoordinates (max (max t.K R) (t.K ^ 2 * R ^ 3))
    ((le_max_left _ _).trans (le_max_left _ _))
    (fun h ↦ (good h).trans ((le_max_right _ _).trans (le_max_left _ _)))
    cup eval leftInv right rightInv cap
    fun ha hb hd he f g ↦ (t.b_tensor_le s split R table col row ha hb hd he f g).trans
      (mul_le_mul_left (le_max_right _ _) _)

namespace WordCoordinates
variable {s : WordMoves Word} (t : WordCoordinates s p v)

theorem norm_id (ha : Word A) (hne : 𝟙 A ≠ 0) : t.norm.size (𝟙 A) = 1 := by
  have h := t.norm.comp_le ha ha ha (𝟙 A) (𝟙 A)
  rw [Category.id_comp] at h
  exact le_antisymm (t.norm.id_le ha)
    (le_of_mul_le_mul_right (by rw [one_mul]; exact h) (t.norm.pos ha ha _ hne))

theorem norm_iso (ha : Word A) (hb : Word B) (hd : Word D) (f : A ⟶ B) (e : B ≅ D)
    (h : s.good e.hom) (hi : s.good e.inv) :
    t.norm.size (f ≫ e.hom) = t.norm.size f := by
  refine le_antisymm ((t.norm.comp_le ha hb hd f _).trans
    (mul_le_of_le_one_right bot_le (t.norm_good h))) ?_
  have u := (t.norm.comp_le ha hd hb (f ≫ e.hom) e.inv).trans
    (mul_le_of_le_one_right bot_le (t.norm_good hi))
  simpa using u

theorem norm_bent (ha : Word A) (hb : Word B) (f : A ⟶ B) :
    t.norm.size (bent f) = t.norm.size f := by
  have a := s.dual ha
  refine le_antisymm ?_ ?_
  · refine (t.norm.comp_le s.unit (s.tensor ha a) (s.tensor hb a)
      (η_ A (Aᘁ)) (f ▷ (Aᘁ : C))).trans ?_
    rw [← tensorHom_id, t.norm.tensor_eq ha hb a a]
    exact (mul_le_of_le_one_left bot_le (t.norm_good (t.cup ha))).trans
      (mul_le_of_le_one_right bot_le (t.norm.id_le a))
  · have h : s.good (B ◁ ε_ A (Aᘁ)) := by
      rw [← id_tensorHom]
      exact s.prod (s.id hb) (t.eval ha)
    have hc := s.comp (s.assoc hb a ha).1 (s.comp h (t.right hb))
    conv_lhs => rw [← unbend (k := k) f, ← tensorHom_id]
    refine (t.norm.comp_le ha (s.tensor s.unit ha) hb _ _).trans
      ((mul_le_of_le_one_left bot_le (t.norm_good (t.leftInv ha))).trans ?_)
    refine (t.norm.comp_le (s.tensor s.unit ha) (s.tensor (s.tensor hb a) ha) hb _ _).trans
      ((mul_le_of_le_one_right bot_le (t.norm_good hc)).trans ?_)
    rw [t.norm.tensor_eq s.unit (s.tensor hb a) ha ha]
    exact mul_le_of_le_one_right bot_le (t.norm.id_le ha)

/-- Transfer of the source norm by testing scalar multiples in the unit
ball. Density suffices in place of a scalar of every exact size. -/
theorem norm_lift (dense : ∀ {a b : ℝ≥0}, a < b → ∃ z, a < v z ∧ v z ≤ b)
    (ha : Word A) (hb : Word B) (f : A ⟶ B) (r : ℝ≥0)
    (lift : ∀ z : k, v z * r ≤ 1 → s.good (z • f)) : t.norm.size f ≤ r := by
  by_contra! gt
  have hp : 0 < t.norm.size f := bot_le.trans_lt gt
  obtain ⟨a, ha', ha''⟩ := exists_between gt
  have ap : 0 < a := bot_le.trans_lt ha'
  obtain ⟨z, hz, hu⟩ := dense ((one_div_lt_one_div hp ap).mpr ha'')
  have h := t.norm_good (lift z ((mul_le_mul' hu ha'.le).trans_eq (one_div_mul_cancel ap.ne')))
  rw [t.norm_scalar ha hb] at h
  exact ((div_lt_iff₀ hp).mp hz).not_ge h

attribute [local instance] Abelian.hasFiniteBiproducts

theorem sums (sums : ∀ {m : ℕ} (U : Fin m → C), (∀ j, Word (U j)) → Word (⨁ U))
    (incl : ∀ {m : ℕ} (U : Fin m → C), (∀ j, Word (U j)) → ∀ j, s.good (biproduct.ι U j))
    (proj : ∀ {m : ℕ} (U : Fin m → C), (∀ j, Word (U j)) → ∀ j, s.good (biproduct.π U j)) :
    t.norm.DirectSumBounds :=
  ⟨sums, fun U h j ↦ t.norm_good (incl U h j), fun U h j ↦ t.norm_good (proj U h j)⟩

end WordCoordinates
end CatLib.Frobenius
