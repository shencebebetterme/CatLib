/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:49:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Braided
public import CatLib.FusionCategory.Frobenius.Grading

/-! # Frobenius divisibility by the neutral component in the braided case

The diagonal subcategory of a product of braided fusion categories
inherits a braiding along its fully faithful tensor inclusion. This lets
us apply the braided divisibility theorem at every stage of the proof of
the neutral-component bound in §9.1 of Hexagon 2612.01644v2.
-/

public section
namespace CatLib.Frobenius
open CategoryTheory FusionCenter DeligneTensorProduct
open scoped Classical
attribute [local instance] fusionProductCategory ClosedSimpleClasses.fusionCategory
  FusionGrading.neutralFusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {G : Type*} [Group G] [Fintype G]

section Standard
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (γ : FusionGrading ℂ C G) (hf : γ.IsFaithful)

include hf

/-- Pair an arbitrary graded braided category with `n` copies of the fixed
one, keeping the common degree. Each new pair multiplies neutral dimensions
and squared norms, while the order of the grading group stays fixed. -/
private theorem braided_diagonal_amplification
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (i : SimpleClass C) (n : ℕ)
    {E : Type 1} [Category.{0} E] [FusionCategory ℂ E] [BraidedCategory E]
    [Fintype (SimpleClass E)] (δ : FusionGrading ℂ E G) (hd : δ.IsFaithful)
    (t : ∀ j : SimpleClass E, j.rep ≅ (doubleDual E).obj j.rep)
    (j : SimpleClass E) (hj : δ.degree j = γ.degree i) :
    IsIntegral ℤ ((Fintype.card G : ℂ) ^ 2 *
      ((γ.componentNorm s 1 ^ 2 / squaredNormOfIso ℂ (s i)) ^ n *
        (δ.componentNorm t 1 ^ 2 / squaredNormOfIso ℂ (t j)))) := by
  induction n generalizing E with
  | zero =>
    let := SimpleClass.fintype ℂ (δ.Component 1)
    let b := simpleDoubleDualIso (C := δ.Component 1) ℂ
    have h := divisibility_of_braided_standard E t j.rep (t j)
    rw [δ.categoricalDim_complex hd t b, ← δ.componentNorm_one t b, mul_pow,
      mul_div_assoc] at h
    simpa only [pow_zero, one_mul] using h
  | succ n ih =>
    let Q := FusionProduct ℂ C E
    let := SimpleClass.fintype ℂ Q
    let w := simpleDoubleDualIso (C := Q) ℂ
    let η := productGrading γ δ
    let S := diagonalClasses η
    let := SimpleClass.fintype ℂ S.Category
    let : BraidedCategory S.Category := BraidedCategory.ofFullyFaithful S.property.ι
    let v := simpleDoubleDualIso (C := S.Category) ℂ
    have deg : η.degree (pairClasses ℂ C E (i,j)) = (γ.degree i, γ.degree i) := by
      rw [productGrading_degree, hj]
    obtain ⟨l, hl, dl⟩ := diagonal_label η _ deg
    have faith : (diagonalGrading η).IsFaithful := by
      intro g
      obtain ⟨a, ha⟩ := hf g
      obtain ⟨b, hb⟩ := hd g
      have eq : η.degree (pairClasses ℂ C E (a,b)) = (g,g) := by
        rw [productGrading_degree, ha, hb]
      obtain ⟨x, -, hx⟩ := diagonal_label η _ eq
      exact ⟨x, hx⟩
    have h := ih (diagonalGrading η) faith v l dl
    rw [componentNorm_diagonal η 1 w v, componentNorm_product γ δ 1 1 s t w,
      squaredNorm_diagonal η w v l, hl, squaredNorm_pair ℂ i j (s i) (t j) w,
      mul_pow, ← div_mul_div_comm, ← mul_assoc (_ ^ n), ← pow_succ] at h
    exact h

/-- The fixed factor `|G|²` in the braided diagonal powers disappears
by the finite-place criterion. -/
theorem graded_divisibility_of_braided_standard
    (t : ∀ j : SimpleClass (γ.Component 1), j.rep ≅ (doubleDual _).obj j.rep)
    (X : C) [Simple X] (u : X ≅ (doubleDual C).obj X) :
    IsIntegral ℤ (categoricalDimOfIso ℂ t ^ 2 / squaredNormOfIso ℂ u) := by
  let s := simpleDoubleDualIso (C := C) ℂ
  let i := SimpleClass.of X
  rw [← γ.componentNorm_one s t, ← squaredNormOfIso_congr ℂ (SimpleClass.repOfIso X) (s i) u]
  apply isIntegral_of_integral_natCast_mul_pow _ (Fintype.card G ^ 2) (pow_pos Fintype.card_pos 2)
  rintro (_ | n) hn
  · exact (lt_irrefl _ hn).elim
  rw [Nat.cast_pow, pow_succ]
  exact braided_diagonal_amplification γ hf s i n γ hf s i rfl

end Standard

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (γ : FusionGrading ℂ C G) (hf : γ.IsFaithful)
    (t : ∀ j : SimpleClass (γ.Component 1), j.rep ≅ (doubleDual _).obj j.rep)
    (X : C) [Simple X]

include hf

/-- The squared neutral-component bound of §9.1 for a faithfully graded braided fusion
category. Both the grading and the braiding pass to the standard model. -/
theorem graded_divisibility_of_braided (u : X ≅ (doubleDual C).obj X) :
    IsIntegral ℤ (categoricalDimOfIso ℂ t ^ 2 / squaredNormOfIso ℂ u) := by
  obtain ⟨D, c, f, e, lin, ⟨mon⟩⟩ := FusionCategory.exists_standard_model ℂ C
  let := SimpleClass.fintype ℂ D
  let : e.inverse.Monoidal := e.inverseMonoidal
  let := BraidedCategory.ofFullyFaithful e.inverse
  let : e.inverse.Linear ℂ := Equivalence.inverseLinear (R := ℂ) e
  let : e.inverse.Additive := Functor.additive_of_preserves_binary_products _
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  let a := SimpleClass.equivOfEquivalence e.symm
  let δ := γ.pullback e.inverse a (fun j ↦ (SimpleClass.mapRepIso e.inverse j).symm)
  have hd : δ.IsFaithful := by
    intro g
    obtain ⟨i, hi⟩ := hf g
    obtain ⟨j, rfl⟩ := a.surjective i
    exact ⟨j, hi⟩
  let := SimpleClass.fintype ℂ (δ.Component 1)
  let b := simpleDoubleDualIso (C := δ.Component 1) ℂ
  let s := simpleDoubleDualIso (C := C) ℂ
  let w := simpleDoubleDualIso (C := D) ℂ
  have dim : categoricalDimOfIso ℂ t = categoricalDimOfIso ℂ b := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne' : (Fintype.card G : ℂ) ≠ 0)
    rw [← γ.categoricalDim_complex hf s t, ← δ.categoricalDim_complex hd w b]
    exact categoricalDimOfIso_equivalence ℂ s w e
  let Y := e.functor.obj X
  let := simple_obj e.functor X
  let v := (SimpleClass.repOfIso Y).symm ≪≫ w (SimpleClass.of Y) ≪≫
    (doubleDual D).mapIso (SimpleClass.repOfIso Y)
  rw [dim, ← squaredNormOfIso_map ℂ e.functor u v]
  exact graded_divisibility_of_braided_standard δ hd b Y v

/-- The neutral component dimension divided by the positive `|X|` is
an algebraic integer in a faithfully graded braided fusion category. -/
theorem graded_divisibility_sqrt_of_braided (u : X ≅ (doubleDual C).obj X) :
    IsIntegral ℤ (categoricalDimOfIso ℂ t / (Real.sqrt (squaredNormOfIso ℂ u).re : ℂ)) :=
  graded_divisibility_sqrt_of_squared γ t X u (graded_divisibility_of_braided γ hf t X u)

/-- In the pseudo-unitary braided case the same conclusion holds for
the Frobenius–Perron dimensions of the neutral component and of `X`. -/
theorem graded_divisibility_fpDim_of_braided (pu : IsPseudoUnitary C) :
    IsIntegral ℤ (fusionGlobalFPDim (C := γ.Component 1) ℂ / fusionFPDim ℂ X) :=
  graded_divisibility_fpDim_of_squared γ X pu fun b ↦
    graded_divisibility_of_braided γ hf b X (BalancedCover.comparison.app X)

end CatLib.Frobenius
