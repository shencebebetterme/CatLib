/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:31:38 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.Vafa.LogDeterminant
public import CatLib.TensorCategory.Ribbon.Casimir
public import CatLib.TensorCategory.Ribbon.MonodromySquare

/-! # Detecting torsion on the fourth tensor power

A lower bound on the determinant weight per dimension of a monodromy
doubles when one input is tensored with itself. Applying this in both
variables contradicts a nonzero extremal Casimir weight.
-/

@[expose] public section
noncomputable section
namespace CatLib.Vafa
open CategoryTheory Limits MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] (χ : Additive kˣ →+ ℚ)
  {C : Type*} [Category* C] [Abelian C] [Linear k C] [LocallyFinite k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

/-- The bound is required after every linear change of coefficients. -/
def Lower (X Y : C) (r : ℚ) : Prop :=
  ∀ (F : C ⥤ C) [F.Additive] [F.Linear k] (W : C),
    Module.finrank k (W ⟶ F.obj (X ⊗ Y)) * r ≤ weight χ F W (doubleBraiding X Y).hom

variable {χ} {X Y : C} {r : ℚ}

omit [LocallyFinite k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem Lower.symm (h : Lower χ X Y r) : Lower χ Y X r := by
  intro F _ _ W
  have e : (doubleBraiding Y X).hom =
      (β_ Y X).hom ≫ (doubleBraiding X Y).hom ≫ (β_ Y X).inv := by
    simp [doubleBraiding]
  rw [e,weight_conj,(Linear.homCongr k (Iso.refl W) (F.mapIso (β_ Y X))).finrank_eq]
  exact h F W

omit [LocallyFinite k C] in
theorem Lower.square (h : Lower χ X Y r) : Lower χ X (Y ⊗ Y) (2*r) := by
  intro F _ _ W
  have b := h (tensorRight Y ⋙ F) W
  change (Module.finrank k (W ⟶ F.obj ((X ⊗ Y) ⊗ Y)) : ℚ) * r ≤
    weight χ F W ((doubleBraiding X Y).hom ▷ Y) at b
  have e := congrArg (weight χ F W) (doubleBraiding_square_braid X Y)
  have u := weight_conj χ F W (α_ X Y Y).symm ((doubleBraiding X Y).hom ▷ Y)
  simp only [Iso.symm_hom,Iso.symm_inv] at u
  rw [weight_comp,weight_comp,weight_comp,u] at e
  rw [← (Linear.homCongr k (Iso.refl W) (F.mapIso (α_ X Y Y))).finrank_eq]
  linarith

variable [RigidCategory C]

/-- No simplicity hypothesis on the unit is needed. -/
theorem square_nonzero (h : ¬ IsZero X) : ¬ IsZero (X ⊗ X) := by
  intro z
  have w : IsZero ((X ⊗ (Xᘁ : C)) ⊗ X) :=
    ((tensorLeft (Xᘁ : C)).map_isZero z).of_iso
      (whiskerRightIso (β_ X (Xᘁ : C)) X ≪≫ α_ (Xᘁ : C) X X)
  have e := ExactPairing.evaluation_coevaluation X (Xᘁ : C)
  rw [w.eq_of_tgt (η_ X (Xᘁ : C) ▷ X) 0,zero_comp] at e
  apply h
  apply (IsZero.iff_id_eq_zero X).mpr
  apply (cancel_epi (λ_ X).hom).mp
  apply (cancel_mono (ρ_ X).inv).mp
  rw [Category.comp_id,← e,comp_zero,zero_comp]

variable (χ)

omit [LocallyFinite k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem balance (F : C ⥤ C) (W X Y : C) :
    2 * weight χ F W (doubleBraiding X Y).hom + weight χ F W ((casimir C).hom.app (X ⊗ Y)) =
    weight χ (tensorRight Y ⋙ F) W ((casimir C).hom.app X) +
    weight χ (tensorLeft X ⋙ F) W ((casimir C).hom.app Y) := by
  have e := congrArg (weight χ F W) (casimir_tensor X Y)
  rw [weight_comp,weight_comp,tensorHom_def,weight_comp] at e
  rw [two_mul,add_assoc,add_comm (weight χ F W (doubleBraiding X Y).hom)
    (weight χ F W ((casimir C).hom.app (X ⊗ Y)))]
  exact e


variable [IsAlgClosed k] {χ} {M : ℚ}

/-- A positive extremal weight on a simple object is impossible.
The two doublings would give a lower bound of 2M per dimension,
whereas the Casimir identity gives an upper bound of 3M/2. -/
theorem extremal (b : ∀ S : C, Simple S → ∀ a : k, (casimir C).hom.app S = a • 𝟙 S →
    |log χ a| ≤ M) (nz : ¬ IsZero X) {a : k} (ha : a ≠ 0)
    (s : (casimir C).hom.app X = a • 𝟙 X) (e : log χ a = M) : M ≤ 0 := by
  have low : Lower χ X X (M/2) := by
    intro F _ _ W
    have w := balance χ F W X X
    have d := (abs_le.mp (weight_bound χ F W (casimir C) M b (X ⊗ X))).2
    let n : ℚ := Module.finrank k (W ⟶ F.obj (X ⊗ X))
    have l : weight χ (tensorRight X ⋙ F) W ((casimir C).hom.app X) = n * M := by
      rw [s,← e]
      exact weight_scalar χ (tensorRight X ⋙ F) W ha X
    have r : weight χ (tensorLeft X ⋙ F) W ((casimir C).hom.app X) = n * M := by
      rw [s,← e]
      exact weight_scalar χ (tensorLeft X ⋙ F) W ha X
    rw [l,r] at w
    dsimp only [n] at w
    linarith
  let Y := X ⊗ X
  let W := Y ⊗ Y
  have nw : ¬ IsZero W := square_nonzero (square_nonzero nz)
  have : Nontrivial (W ⟶ W) := ⟨⟨𝟙 W,0,mt (IsZero.iff_id_eq_zero W).mpr nw⟩⟩
  let n : ℚ := Module.finrank k (W ⟶ W)
  have hn : 0 < n := by
    unfold n
    exact_mod_cast Module.finrank_pos (R := k) (M := W ⟶ W)
  have b₄ : n * (2*(2*(M/2))) ≤ weight χ (𝟭 C) W (doubleBraiding Y Y).hom :=
    low.square.symm.square (𝟭 C) W
  have l : weight χ (tensorRight Y ⋙ 𝟭 C) W ((casimir C).hom.app Y) ≤ n*M :=
    (abs_le.mp (weight_bound χ _ W (casimir C) M b Y)).2
  have r : weight χ (tensorLeft Y ⋙ 𝟭 C) W ((casimir C).hom.app Y) ≤ n*M :=
    (abs_le.mp (weight_bound χ _ W (casimir C) M b Y)).2
  have d : -(n*M) ≤ weight χ (𝟭 C) W ((casimir C).hom.app (Y ⊗ Y)) :=
    (abs_le.mp (weight_bound χ (𝟭 C) W (casimir C) M b (Y ⊗ Y))).1
  apply nonpos_of_mul_nonpos_right _ hn
  linarith only [l,r,d,b₄,balance χ (𝟭 C) W Y Y]


variable (k)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem exists_scalar (X : C) [Simple X] :
    ∃ a : kˣ, (casimir C).hom.app X = (a : k) • 𝟙 X := by
  let t : X ⟶ X := (casimir C).hom.app X
  have : IsIso t := by unfold t; infer_instance
  obtain ⟨a,e⟩ := endomorphism_simple_eq_smul_id k t
  have ne : a ≠ 0 := by
    intro h
    rw [h,zero_smul] at e
    exact (isIso_iff_nonzero t).mp this e.symm
  exact ⟨Units.mk0 a ne,e.symm⟩

def scalar (i : SimpleClass C) : kˣ := (exists_scalar k i.rep).choose

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem scalar_eq (X : C) [Simple X] :
    (casimir C).hom.app X = (scalar k (SimpleClass.of X) : k) • 𝟙 X := by
  let f := (SimpleClass.repOfIso X).hom
  have e : f ≫ (casimir C).hom.app X = (casimir C).hom.app (SimpleClass.of X).rep ≫ f :=
    (casimir C).hom.naturality f
  apply (cancel_epi f).mp
  rw [e,(exists_scalar k (SimpleClass.of X).rep).choose_spec]
  simp [scalar]

variable [Finite (SimpleClass C)] {k}

theorem log_scalar (χ : Additive kˣ →+ ℚ) (i : SimpleClass C) :
    log χ (scalar k i : k) = 0 := by
  have : Nonempty (SimpleClass C) := ⟨i⟩
  obtain ⟨j,h⟩ := Finite.exists_max fun j : SimpleClass C => |log χ (scalar k j : k)|
  let a : k := scalar k j
  have b : ∀ S : C, Simple S → ∀ x : k, (casimir C).hom.app S = x • 𝟙 S →
      |log χ x| ≤ |log χ a| := by
    intro S s x hx
    have e : x = (scalar k (SimpleClass.of S) : k) :=
      smul_left_injective k (id_nonzero S) (hx.symm.trans (scalar_eq k S))
    rw [e]
    exact h _
  have ha : a ≠ 0 := Units.ne_zero _
  have u : |log χ a| ≤ 0 := by
    rcases le_total 0 (log χ a) with p|p
    · exact extremal b (Simple.not_isZero j.rep) ha (exists_scalar k j.rep).choose_spec
        (abs_of_nonneg p).symm
    · have e (x : k) : log (-χ) x = -log χ x := by simp [log]; split <;> simp
      apply extremal (χ := -χ) (X := j.rep) _ (Simple.not_isZero _) ha
        (exists_scalar k j.rep).choose_spec
      · rw [e,abs_of_nonpos p]
      · intro S s x hx
        rw [e,abs_neg]
        exact b S s x hx
  exact abs_nonpos_iff.mp ((h i).trans u)

theorem scalar_torsion (k : Type*) [Field k] [IsAlgClosed k] [Linear k C] [LocallyFinite k C]
    [MonoidalLinear k C] (i : SimpleClass C) : IsOfFinOrder (scalar k i) := by
  apply isOfFinOrder_of_log_eq_zero
  intro χ
  simpa [log] using log_scalar χ i

end CatLib.Vafa
