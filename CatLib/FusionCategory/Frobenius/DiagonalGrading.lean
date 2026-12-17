/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:31:45 +08:00
-/
module

public import CatLib.FusionCategory.Grading.DimensionDescent
public import CatLib.FusionCategory.TensorClosedSimples

/-! # Restriction of a product-group grading to the diagonal subgroup

Only the full fusion subcategory on labels of degree `(g,g)` is retained.
The grading on it has the original squared-norm sum in each such degree.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] ClosedSimpleClasses.fusionCategory
variable {k G : Type*} [Field k] [IsAlgClosed k] [Group G]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (η : FusionGrading k C (G × G))

/-- Keep precisely the simple objects whose two degrees agree. -/
def diagonalClasses : ClosedSimpleClasses k C :=
  ClosedSimpleClasses.ofTensorClosed k (fun i => (η.degree i).1 = (η.degree i).2)
    (by rw [η.degree_unit]; rfl) (by
      intro i j l hi hj nz
      have h : (fusionPositiveBasis (C := C) k).coeff i j l ≠ 0 := by
        change (fusionClassBasis k).repr ((fusionClassBasis k) i * (fusionClassBasis k) j) l ≠ 0
        rw [fusionClassBasis_mul_coeff]
        exact_mod_cast nz
      rw [η.mul_degree i j l h, Prod.fst_mul, Prod.snd_mul, hi, hj])

local notation "S" => diagonalClasses η
variable [Fintype (SimpleClass (diagonalClasses η).Category)]

/-- Grade the diagonal subcategory by either coordinate. -/
def diagonalGrading : FusionGrading k (S).Category G := by
  let fst : FusionGrading k C G := {
    degree := fun i => (η.degree i).1
    mul_degree := fun i j l h => congrArg Prod.fst (η.mul_degree i j l h) }
  exact fst.pullback (S).property.ι (fun i => ((S).simpleEquiv i).1)
    (fun i => ((S).underlyingRepIso i).symm)

theorem diagonalGrading_degree (i : SimpleClass (S).Category) :
    (diagonalGrading η).degree i = (η.degree ((S).simpleEquiv i).1).1 := rfl

/-- A simple of bidegree `(g,g)` lifts to degree `g` in the diagonal subcategory. -/
theorem diagonal_label (i : SimpleClass C) {g : G} (hi : η.degree i = (g,g)) :
    ∃ j : SimpleClass (S).Category, ((S).simpleEquiv j).1 = i ∧
      (diagonalGrading η).degree j = g := by
  have h : (S).mem i := by
    change (η.degree i).1 = (η.degree i).2
    rw [hi]
  obtain ⟨j, hj⟩ := (S).simpleEquiv.surjective ⟨i,h⟩
  exact ⟨j, congrArg Subtype.val hj, by rw [diagonalGrading_degree, hj]; exact congrArg Prod.fst hi⟩

omit [Fintype (SimpleClass (diagonalClasses η).Category)] in
/-- The inclusion preserves squared norms on the diagonal subcategory. -/
theorem squaredNorm_diagonal
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (t : ∀ i : SimpleClass (S).Category, i.rep ≅ (doubleDual _).obj i.rep)
    (i : SimpleClass (S).Category) :
    squaredNormOfIso k (t i) = squaredNormOfIso k (s ((S).simpleEquiv i).1) := by
  let F := (S).property.ι
  let e : ((S).simpleEquiv i).1.rep ≅ F.obj i.rep := (S).underlyingRepIso i
  let : Simple (F.obj i.rep) := (S).simple_underlying i.rep
  let u := e.symm ≪≫ s ((S).simpleEquiv i).1 ≪≫ (doubleDual C).mapIso e
  exact (squaredNormOfIso_map k F (t i) u).symm.trans (squaredNormOfIso_congr k e _ _).symm

/-- The homogeneous piece of degree `g` retains exactly the original
contribution of degree `(g,g)`. -/
theorem componentNorm_diagonal (g : G)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (t : ∀ i : SimpleClass (S).Category, i.rep ≅ (doubleDual _).obj i.rep) :
    (diagonalGrading η).componentNorm t g = η.componentNorm s (g,g) := by
  let f (i : SimpleClass C) := if η.degree i = (g,g) then squaredNormOfIso k (s i) else 0
  have vanish : (∑ i : {i // ¬ (S).mem i}, f i.val) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ite_eq_right fun heq => i.property ?_
    change (η.degree i.val).1 = (η.degree i.val).2
    rw [heq]
  have rhs : η.componentNorm s (g,g) = ∑ i, f i :=
    Finset.sum_congr rfl fun i _ => by by_cases h : η.degree i = (g,g) <;> simp [f,h]
  rw [rhs]
  rw [← Fintype.sum_subtype_add_sum_subtype (S).mem f, vanish, add_zero]
  refine Fintype.sum_equiv (S).simpleEquiv _ _ fun i => ?_
  have hi : (η.degree ((S).simpleEquiv i).1).1 = (η.degree ((S).simpleEquiv i).1).2 :=
    ((S).simpleEquiv i).property
  have h : η.degree ((S).simpleEquiv i).1 = (g,g) ↔ (diagonalGrading η).degree i = g :=
    ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h (hi.symm.trans h)⟩
  simp only [f, h, squaredNorm_diagonal η s t]

end CatLib.Frobenius
