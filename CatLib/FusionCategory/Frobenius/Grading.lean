/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:33:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiagonalGrading
public import CatLib.FusionCategory.Frobenius.GradedProduct
public import CatLib.FusionCategory.Frobenius.Transport
public import CatLib.FusionCategory.GoodReduction.Dimension
public import CatLib.FusionCategory.Grading.IntrinsicDimension
public import CatLib.NumberTheory.PowerBounded

/-! # Divisibility by the dimension of the neutral component

The faithful-grading consequence of Proposition 9.1 in §9.1 of Burciu and
Palcoux, Hexagon 2612.01644v2. The diagonal powers
are constructed recursively from a Deligne product and the full fusion
subcategory where the two degrees agree. Theorem 1.1 is an explicit input.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory FusionCenter DeligneTensorProduct
open scoped Classical
attribute [local instance] fusionProductCategory ClosedSimpleClasses.fusionCategory
  FusionGrading.neutralFusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {G : Type*} [Group G]

section Powers
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)}
    [Category.{u} C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (γ : FusionGrading k C G)

/-- In the diagonal power `C[n]`, the weight of the neutral component is
`dim(C₁)^n` and the simple diagonal pair has squared norm `(|X|²)^n`. -/
theorem exists_diagonal_power (hf : γ.IsFaithful)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) (i : SimpleClass C)
    (n : ℕ) (hn : 0 < n) :
    ∃ (E : Type (u+1)) (_ : Category.{u} E) (_ : FusionCategory k E)
      (_ : Fintype (SimpleClass E)) (δ : FusionGrading k E G)
      (t : ∀ j : SimpleClass E, j.rep ≅ (doubleDual E).obj j.rep) (j : SimpleClass E),
      δ.IsFaithful ∧ δ.degree j = γ.degree i ∧ δ.componentNorm t 1 = γ.componentNorm s 1 ^ n ∧
      squaredNormOfIso k (t j) = squaredNormOfIso k (s i) ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    exact ⟨C, inferInstance, inferInstance, inferInstance, γ, s, i, hf, rfl,
      (pow_one _).symm, (pow_one _).symm⟩
  | succ n _ ih =>
    obtain ⟨E, c, f, a, δ, t, j, hd, hj, hc, hs⟩ := ih
    let Q := FusionProduct k E C
    let := SimpleClass.fintype k Q
    let w := simpleDoubleDualIso (C := Q) k
    let η := productGrading δ γ
    let S := diagonalClasses η
    let := SimpleClass.fintype k S.Category
    let v := simpleDoubleDualIso (C := S.Category) k
    have deg : η.degree (pairClasses k E C (j,i)) = (γ.degree i, γ.degree i) := by
      rw [productGrading_degree, hj]
    obtain ⟨l, hl, dl⟩ := diagonal_label η _ deg
    refine ⟨S.Category, inferInstance, inferInstance, inferInstance,
      diagonalGrading η, v, l, ?_, dl, ?_, ?_⟩
    · intro g
      obtain ⟨b, hb⟩ := hd g
      obtain ⟨a, ha⟩ := hf g
      have eq : η.degree (pairClasses k E C (b,a)) = (g,g) := by
        rw [productGrading_degree, hb, ha]
      obtain ⟨x, -, hx⟩ := diagonal_label η _ eq
      exact ⟨x,hx⟩
    · rw [componentNorm_diagonal η 1 w v, componentNorm_product δ γ 1 1 t s w, hc, pow_succ]
    · rw [squaredNorm_diagonal η w v l, hl, squaredNorm_pair k j i (t j) (s i) w, hs, pow_succ]

end Powers

variable [Fintype G]

/-- The squared neutral-component bound of §9.1. The ordinary divisibility theorem
for the diagonal powers yields `|G|² * (dim(C₁)² / |X|²)^n` integral for
every `n > 0`, hence integrality without the group-order factor. -/
theorem graded_divisibility_standard
    (h : ∀ (E : Type 1) [Category.{0} E] [FusionCategory ℂ E], Divisibility E)
    {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (γ : FusionGrading ℂ C G) (hf : γ.IsFaithful)
    (t : ∀ j : SimpleClass (γ.Component 1), j.rep ≅ (doubleDual _).obj j.rep)
    (X : C) [Simple X] (u : X ≅ (doubleDual C).obj X) :
    IsIntegral ℤ (categoricalDimOfIso ℂ t ^ 2 / squaredNormOfIso ℂ u) := by
  let s := simpleDoubleDualIso (C := C) ℂ
  let i := SimpleClass.of X
  rw [← squaredNormOfIso_congr ℂ (SimpleClass.repOfIso X) (s i) u]
  apply isIntegral_of_integral_natCast_mul_pow _ (Fintype.card G ^ 2) (pow_pos Fintype.card_pos 2)
  intro n hn
  obtain ⟨E, c, f, a, δ, v, j, hd, -, hc, hs⟩ := exists_diagonal_power γ hf s i n hn
  let := SimpleClass.fintype ℂ (δ.Component 1)
  let b := simpleDoubleDualIso (C := δ.Component 1) ℂ
  have hint := h E v j.rep (v j)
  rw [δ.categoricalDim_complex hd v b, ← δ.componentNorm_one v b, hc, γ.componentNorm_one s t, hs,
    mul_pow, mul_div_assoc, ← pow_mul, mul_comm n, pow_mul, ← div_pow] at hint
  rw [Nat.cast_pow]
  exact hint

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (h : ∀ (E : Type 1) [Category.{0} E] [FusionCategory ℂ E], Divisibility E)
    (γ : FusionGrading ℂ C G) (hf : γ.IsFaithful)
    (t : ∀ j : SimpleClass (γ.Component 1), j.rep ≅ (doubleDual _).obj j.rep)
    (X : C) [Simple X]

include h hf

/-- The squared divisibility statement for any faithfully graded category,
regardless of its object and morphism universes. -/
theorem graded_divisibility (u : X ≅ (doubleDual C).obj X) :
    IsIntegral ℤ (categoricalDimOfIso ℂ t ^ 2 / squaredNormOfIso ℂ u) := by
  obtain ⟨D, c, f, e, lin, ⟨mon⟩⟩ := FusionCategory.exists_standard_model ℂ C
  let := SimpleClass.fintype ℂ D
  let : e.inverse.Monoidal := e.inverseMonoidal
  let : e.inverse.Linear ℂ := Equivalence.inverseLinear (R := ℂ) e
  let : e.inverse.Additive := Functor.additive_of_preserves_binary_products _
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  let a := SimpleClass.equivOfEquivalence e.symm
  let δ := γ.pullback e.inverse a (fun j => (SimpleClass.mapRepIso e.inverse j).symm)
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
  exact graded_divisibility_standard h δ hd b Y v

omit h hf [Fintype G] in
/-- For a fixed simple, integrality of the squared quotient implies
integrality of the quotient by the positive real norm `|X|`. -/
theorem graded_divisibility_sqrt_of_squared (u : X ≅ (doubleDual C).obj X)
    (sq : IsIntegral ℤ (categoricalDimOfIso ℂ t ^ 2 / squaredNormOfIso ℂ u)) :
    IsIntegral ℤ (categoricalDimOfIso ℂ t / (Real.sqrt (squaredNormOfIso ℂ u).re : ℂ)) := by
  let s := simpleDoubleDualIso (C := C) ℂ
  obtain ⟨r,hr,eq⟩ := squaredNormOfIso_positive s (SimpleClass.of X)
  have hu := (squaredNormOfIso_congr ℂ (SimpleClass.repOfIso X) _ u).symm.trans eq
  apply IsIntegral.of_pow (by decide : 0 < 2)
  rw [div_pow, hu, Complex.ofReal_re, ← Complex.ofReal_pow, Real.sq_sqrt hr.le, ← hu]
  exact sq

omit h hf [Fintype G] in
/-- In a pseudo-unitary category the neutral dimension and squared norm
can be evaluated using Frobenius–Perron dimensions in the same category. -/
theorem graded_divisibility_fpDim_of_squared (pu : IsPseudoUnitary C)
    (hsq : ∀ t : ∀ j : SimpleClass (γ.Component 1), j.rep ≅ (doubleDual _).obj j.rep,
      IsIntegral ℤ (categoricalDimOfIso ℂ t ^ 2 /
        squaredNormOfIso ℂ (BalancedCover.comparison.app X))) :
    IsIntegral ℤ (fusionGlobalFPDim (C := γ.Component 1) ℂ / fusionFPDim ℂ X) := by
  let := SimpleClass.fintype ℂ (γ.Component 1)
  let b := simpleDoubleDualIso (C := γ.Component 1) ℂ
  let F := (γ.component ℂ C 1).ι
  have dim : categoricalDimOfIso ℂ b = (fusionGlobalFPDim (C := γ.Component 1) ℂ : ℂ) := by
    unfold categoricalDimOfIso
    rw [fusionGlobalFPDim_eq_sum]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    let : Simple (F.obj i.rep) := γ.simple_underlying i.rep
    let v := BalancedCover.comparison.app (F.obj i.rep)
    rw [← squaredNormOfIso_map ℂ F (b i) v, squaredNorm_eq_fpDim_sq pu,
      fusionFPDim_map ℂ F (fun A B => (Functor.Monoidal.μIso F A B).symm)
        (Functor.Monoidal.εIso F).symm, Complex.ofReal_pow]
  have sq := hsq b
  rw [dim, squaredNorm_eq_fpDim_sq pu (X := X), ← div_pow, ← Complex.ofReal_div,
    ← Complex.ofReal_pow] at sq
  apply IsIntegral.of_pow (by decide : 0 < 2)
  exact (isIntegral_algebraMap_iff (B := ℂ)).mp sq

/-- The faithful-grading bound of §9.1 for the positive real square root `|X|` of the squared norm. -/
theorem graded_divisibility_sqrt (u : X ≅ (doubleDual C).obj X) :
    IsIntegral ℤ (categoricalDimOfIso ℂ t / (Real.sqrt (squaredNormOfIso ℂ u).re : ℂ)) :=
  graded_divisibility_sqrt_of_squared γ t X u (graded_divisibility h γ hf t X u)

/-- The faithful-grading FP bound of §9.1 for a pseudo-unitary
category, with the actual neutral component as numerator. -/
theorem graded_divisibility_fpDim (pu : IsPseudoUnitary C) :
    IsIntegral ℤ (fusionGlobalFPDim (C := γ.Component 1) ℂ / fusionFPDim ℂ X) :=
  graded_divisibility_fpDim_of_squared γ X pu fun b ↦
    graded_divisibility h γ hf b X (BalancedCover.comparison.app X)

end CatLib.Frobenius
