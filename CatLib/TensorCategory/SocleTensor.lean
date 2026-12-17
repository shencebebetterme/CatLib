/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:33:57 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.LoewyLength
public import CatLib.CategoryTheory.Abelian.SocleStep
public import CatLib.TensorCategory.TensorOfQuotients
public import CatLib.TensorCategory.TensorStructure
public import Mathlib.CategoryTheory.Subobject.Limits

/-! # The tensor product of the socle filtrations (EGNO 4.12.6)

Map each term Xᵢ ⊗ Yⱼ of the product filtration into the corresponding
socle layer of X ⊗ Y. Modulo the preceding layer both lower faces vanish,
so the map descends to (Xᵢ/Xᵢ₋₁) ⊗ (Yⱼ/Yⱼ₋₁). The Chevalley property makes
that source semisimple. Treating one summand at a time avoids any choice of
splittings of the two original filtrations.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] {X Y : C}

omit [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] in
private theorem comp_quotient_zero {A B : C} {P : Subobject B} {f : A ⟶ B}
    (h : P.Factors f) : f ≫ cokernel.π P.arrow = 0 := by
  rw [← P.factorThru_arrow _ h, Category.assoc, cokernel.condition, comp_zero]

/-- The induction step for the two filtrations. The hypotheses on the two
faces say that their images lie in the preceding layer P of the target. -/
theorem HasChevalleyProperty.tensor_step (h : HasChevalleyProperty (C := C))
    {S : Subobject X} {T : Subobject Y} {P : Subobject (X ⊗ Y)}
    {U : Subobject (cokernel S.arrow)} {V : Subobject (cokernel T.arrow)}
    {W : Subobject (cokernel P.arrow)}
    (hu : IsFiniteSemisimple (U : C)) (hv : IsFiniteSemisimple (V : C)) (hw : IsSocle W)
    (left : P.Factors (S.arrow ⊗ₘ ((Subobject.pullback (cokernel.π T.arrow)).obj V).arrow))
    (right : P.Factors (((Subobject.pullback (cokernel.π S.arrow)).obj U).arrow ⊗ₘ T.arrow)) :
    ((Subobject.pullback (cokernel.π P.arrow)).obj W).Factors
      (((Subobject.pullback (cokernel.π S.arrow)).obj U).arrow ⊗ₘ
        ((Subobject.pullback (cokernel.π T.arrow)).obj V).arrow) := by
  let A := (Subobject.pullback (cokernel.π S.arrow)).obj U
  let B := (Subobject.pullback (cokernel.π T.arrow)).obj V
  obtain ⟨i, p, z, hi, _, s⟩ := shortExact_pullback_cokernel S U
  obtain ⟨j, q, z', hj, _, t⟩ := shortExact_pullback_cokernel T V
  let f := (A.arrow ⊗ₘ B.arrow) ≫ cokernel.π P.arrow
  have killLeft : i ▷ (B : C) ≫ f = 0 := by
    dsimp only [f, A]
    rw [whiskerRight_comp_tensorHom_assoc, hi]
    exact comp_quotient_zero left
  have killRight : (A : C) ◁ j ≫ f = 0 := by
    dsimp only [f, B]
    rw [whiskerLeft_comp_tensorHom_assoc, hj]
    exact comp_quotient_zero right
  obtain ⟨g, hg⟩ := tensor_quotient_desc s t f killLeft killRight
  obtain ⟨a, ha⟩ := hw.factors (h.tensor hu hv) g
  apply pullback_factors
  change W.Factors f
  rw [← hg, ← ha]
  exact Subobject.factors_of_factors_right _ (Subobject.factors_comp_arrow a)

variable (k : Type*) [Field k] [Linear k C] [LocallyFinite k C]
include k

/-- Simultaneous induction on the target layer. With stages numbered from zero,
the image of Sᵢ ⊗ Tⱼ lies in stage n whenever i + j ≤ n + 1. -/
theorem IsSocleLayer.tensor_factors (h : HasChevalleyProperty (C := C))
    {i j n : ℕ} {S : Subobject X} {T : Subobject Y} {P : Subobject (X ⊗ Y)}
    (s : IsSocleLayer X i S) (t : IsSocleLayer Y j T) (p : IsSocleLayer (X ⊗ Y) n P)
    (bound : i + j ≤ n + 1) : P.Factors (S.arrow ⊗ₘ T.arrow) := by
  induction p generalizing i j S T with
  | zero =>
    have hzero : i = 0 ∨ j = 0 := by omega
    rcases hzero with rfl | rfl
    · cases s
      simp [Subobject.factors_zero]
    · cases t
      simp [Subobject.factors_zero]
  | succ prev W hw ih =>
    cases s with
    | zero => simp [Subobject.factors_zero]
    | succ s' U hu =>
      cases t with
      | zero => simp [Subobject.factors_zero]
      | succ t' V hv =>
        exact h.tensor_step (hu.semisimple k) (hv.semisimple k) hw
          (ih s' (t'.succ V hv) (by omega)) (ih (s'.succ U hu) t' (by omega))

/-- The endpoint of the convolution filtration, with arbitrary upper bounds
on the two numbers of socle layers. -/
theorem IsSocleLayer.tensor_top (h : HasChevalleyProperty (C := C)) {i j n : ℕ}
    (s : IsSocleLayer X i ⊤) (t : IsSocleLayer Y j ⊤) (bound : i + j ≤ n + 1) :
    IsSocleLayer (X ⊗ Y) n ⊤ := by
  obtain ⟨P, p⟩ := IsSocleLayer.exists_layer k (X ⊗ Y) n
  have hf := IsSocleLayer.tensor_factors k h s t p bound
  have : Epi P.arrow := epi_of_epi_fac (Subobject.factorThru_arrow _ _ hf)
  have : IsIso P.arrow := isIso_of_mono_of_epi _
  rwa [← Subobject.eq_top_of_isIso_arrow P]

/-- EGNO 4.12.6, in the category filtration of Definition 1.13.2. -/
theorem HasChevalleyProperty.tensor_mem_coradical (h : HasChevalleyProperty (C := C))
    {i j : ℕ} (s : coradicalFiltration C i X) (t : coradicalFiltration C j Y) :
    coradicalFiltration C (i + j) (X ⊗ Y) := by
  obtain ⟨a, ha, sa⟩ := s
  obtain ⟨b, hb, tb⟩ := t
  exact ⟨i + j + 1, le_rfl, IsSocleLayer.tensor_top k h sa tb (by omega)⟩

/-- The numerical bound (4.16), including zero factors with natural subtraction. -/
theorem HasChevalleyProperty.loewyLength_tensor_le (h : HasChevalleyProperty (C := C))
    (X Y : C) :
    loewyLength k (X ⊗ Y) ≤ loewyLength k X + loewyLength k Y - 1 := by
  apply loewyLength_le k
  exact IsSocleLayer.tensor_top k h (loewyLength_spec k X) (loewyLength_spec k Y) (by omega)

end CatLib
