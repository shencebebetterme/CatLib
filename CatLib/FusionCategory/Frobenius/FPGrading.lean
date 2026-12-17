/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:58:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Grading
public import CatLib.TensorCategory.Crossed.Faithful

/-! # Graded Frobenius–Perron divisibility

For the first implication in Corollary 9.2, ordinary FP divisibility in all
categories implies divisibility with the neutral dimension in the numerator.
Use Deligne powers restricted to the diagonal subgroup, then cancel the
fixed group order by testing all powers. No pseudo-unitarity is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter DeligneTensorProduct
open scoped Classical
attribute [local instance] fusionProductCategory
  ClosedSimpleClasses.fusionCategory FusionGrading.neutralFusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Powers
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C D : Type (u+1)}
    [Category.{u} C] [Category.{u} D] [FusionCategory k C] [FusionCategory k D]
    {G H : Type*} [Group G] [Group H]

variable (k) in
/-- The simple pair has the product of the two FP dimensions. -/
theorem fpDim_pair (i : SimpleClass C) (j : SimpleClass D) :
    fusionFPDim k (pairClasses k C D (i,j)).rep = fusionFPDim k i.rep * fusionFPDim k j.rep := by
  let F := leftFactor k C D
  let R := rightFactor k C D
  rw [fusionFPDim_iso k (pairClassesRepIso k C D i j), fusionFPDim_tensor,
    fusionFPDim_map k F (fun X Y => (Functor.Monoidal.μIso F X Y).symm)
      (Functor.Monoidal.εIso F).symm,
    fusionFPDim_map k R (fun X Y => (Functor.Monoidal.μIso R X Y).symm)
      (Functor.Monoidal.εIso R).symm]

variable [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
    (γ : FusionGrading k C G) (δ : FusionGrading k D H)

private theorem neutral_sum :
    γ.neutralClasses.fpDim =
      ∑ i : SimpleClass C, if γ.degree i = 1 then fusionFPDim k i.rep ^ 2 else 0 := by
  rw [ClosedSimpleClasses.fpDim_eq_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with hi hj hj <;> first | rfl | contradiction

/-- The neutral FP dimension is multiplicative under product gradings. -/
theorem neutral_fpDim_product [Fintype (SimpleClass (FusionProduct k C D))] :
    (productGrading γ δ).neutralClasses.fpDim = γ.neutralClasses.fpDim * δ.neutralClasses.fpDim := by
  rw [neutral_sum, neutral_sum, neutral_sum, ← (pairClasses k C D).sum_comp,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [productGrading_degree, fpDim_pair k i j, mul_pow]
  by_cases hi : γ.degree i = 1 <;> by_cases hj : δ.degree j = 1 <;> simp [hi, hj]

variable (η : FusionGrading k C (G × G))

/-- FP dimensions are preserved by passage to the diagonal subcategory. -/
theorem fpDim_diagonal (i : SimpleClass (diagonalClasses η).Category) :
    fusionFPDim k i.rep = fusionFPDim k (((diagonalClasses η).simpleEquiv i).1).rep := by
  rw [(diagonalClasses η).fpDim_obj, fusionFPDim_iso k ((diagonalClasses η).underlyingRepIso i).symm]

/-- The diagonal grading has the same neutral FP dimension as the product grading. -/
theorem neutral_fpDim_diagonal [Fintype (SimpleClass (diagonalClasses η).Category)] :
    (diagonalGrading η).neutralClasses.fpDim = η.neutralClasses.fpDim := by
  let S := diagonalClasses η
  let f (i : SimpleClass C) := if η.degree i = 1 then fusionFPDim k i.rep ^ 2 else 0
  have vanish : (∑ i : {i // ¬ S.mem i}, f i.val) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ite_eq_right fun heq => i.property ?_
    change (η.degree i.val).1 = (η.degree i.val).2
    rw [heq]
    rfl
  have rhs : η.neutralClasses.fpDim = ∑ i, f i := by
    rw [neutral_sum]
    exact Finset.sum_congr rfl fun i _ => by by_cases h : η.degree i = 1 <;> simp [f, h]
  rw [neutral_sum (diagonalGrading η), rhs, ← Fintype.sum_subtype_add_sum_subtype S.mem f, vanish, add_zero]
  refine Fintype.sum_equiv S.simpleEquiv _ _ fun i => ?_
  have hi : (η.degree (S.simpleEquiv i).1).1 = (η.degree (S.simpleEquiv i).1).2 :=
    (S.simpleEquiv i).property
  have h : η.degree (S.simpleEquiv i).1 = 1 ↔ (diagonalGrading η).degree i = 1 :=
    ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h (hi.symm.trans h)⟩
  simp only [f, h, fpDim_diagonal η]
  split_ifs <;> rfl

/-- The simple and the neutral dimension of a diagonal power both have
the expected FP dimensions, irrespective of pseudo-unitarity. -/
theorem exists_fp_diagonal_power (hf : γ.IsFaithful)
    (i : SimpleClass C)
    (n : ℕ) (hn : 0 < n) :
    ∃ (E : Type (u+1)) (_ : Category.{u} E) (_ : FusionCategory k E)
      (_ : Fintype (SimpleClass E)) (δ : FusionGrading k E G)
      (j : SimpleClass E),
      δ.IsFaithful ∧ δ.degree j = γ.degree i ∧ δ.neutralClasses.fpDim = γ.neutralClasses.fpDim ^ n ∧
      fusionFPDim k j.rep = fusionFPDim k i.rep ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    exact ⟨C, inferInstance, inferInstance, inferInstance, γ, i, hf, rfl,
      (pow_one _).symm, (pow_one _).symm⟩
  | succ n _ ih =>
    obtain ⟨E, c, f, a, δ, j, hd, hj, hc, hs⟩ := ih
    let Q := FusionProduct k E C
    let := SimpleClass.fintype k Q
    let η := productGrading δ γ
    let S := diagonalClasses η
    let := SimpleClass.fintype k S.Category
    have deg : η.degree (pairClasses k E C (j,i)) = (γ.degree i, γ.degree i) := by
      rw [productGrading_degree, hj]
    obtain ⟨l, hl, dl⟩ := diagonal_label η _ deg
    refine ⟨S.Category, inferInstance, inferInstance, inferInstance,
      diagonalGrading η, l, ?_, dl, ?_, ?_⟩
    · intro g
      obtain ⟨b, hb⟩ := hd g
      obtain ⟨a, ha⟩ := hf g
      have eq : η.degree (pairClasses k E C (b,a)) = (g,g) := by
        rw [productGrading_degree, hb, ha]
      obtain ⟨x, -, hx⟩ := diagonal_label η _ eq
      exact ⟨x,hx⟩
    · rw [neutral_fpDim_diagonal η, neutral_fpDim_product δ γ, hc, pow_succ]
    · rw [fpDim_diagonal η l, hl, fpDim_pair k j i, hs, pow_succ]

end Powers

/-- Ordinary Frobenius–Perron divisibility, as in Corollary 9.2(1). -/
def FPDivisibility (C : Type*) [Category* C] [FusionCategory ℂ C] : Prop :=
  ∀ (X : C) [Simple X], IsIntegral ℤ (fusionGlobalFPDim (C := C) ℂ / fusionFPDim ℂ X)

/-- The FP analogue of the neutral-component bound in §9.1 from ordinary FP divisibility in
all categories. No assumption on the intrinsic categorical dimensions is needed. -/
theorem graded_fpDivisibility
    (h : ∀ (E : Type 1) [Category.{0} E] [FusionCategory ℂ E], FPDivisibility E)
    {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {G : Type*} [Group G] [Fintype G] (γ : FusionGrading ℂ C G) (hf : γ.IsFaithful)
    (X : C) [Simple X] :
    IsIntegral ℤ (γ.neutralClasses.fpDim / fusionFPDim ℂ X) := by
  apply isIntegral_of_integral_natCast_mul_pow _ (Fintype.card G) Fintype.card_pos
  intro n hn
  obtain ⟨E, c, f, a, δ, j, hd, _, hc, hs⟩ := exists_fp_diagonal_power γ hf (SimpleClass.of X) n hn
  have hi := h E j.rep
  rw [δ.faithful_iff_fpDim.mp hd, hc, hs, fusionFPDim_iso ℂ (SimpleClass.repOfIso X),
    mul_div_assoc, ← div_pow] at hi
  exact hi

end CatLib.Frobenius
