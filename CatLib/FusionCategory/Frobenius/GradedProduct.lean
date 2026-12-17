/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:30:41 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneExteriorHom
public import CatLib.FusionCategory.Frobenius.DeligneNorm
public import CatLib.FusionCategory.Grading.DimensionDescent

/-! # Grading the Deligne product by the product group

In the matrix model the exterior Hom formula gives the fusion rules of
pairs of labels. Squared norms and the sums in each degree then factor.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory DeligneTensorProduct FusionCenter
open scoped Classical
attribute [local instance] fusionProductCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C D : Type (u+1)} [Category.{u} C]
    [Category.{u} D] [FusionCategory k C] [FusionCategory k D]
local notation "Q" => FusionProduct k C D
local notation "e" => pairClasses k C D

/-- Fusion coefficients for pairs are products of the two fusion coefficients. -/
theorem pairMultiplicity (i j l : SimpleClass C × SimpleClass D) :
    fusionMultiplicity k ((e) i).rep ((e) j).rep ((e) l).rep =
      fusionMultiplicity k i.1.rep j.1.rep l.1.rep *
        fusionMultiplicity k i.2.rep j.2.rep l.2.rep := by
  let T := ofFusion k C D
  let F := T.tensor.obj
  let X (a : SimpleClass C × SimpleClass D) := (a.1.rep, a.2.rep)
  let iso (a : SimpleClass C × SimpleClass D) : ((e) a).rep ≅ F.obj (X a) :=
    pairClassesRepIso k C D a.1 a.2 ≪≫
      Functor.Monoidal.μIso (purePairs k C D) (a.1.rep, 𝟙_ D) (𝟙_ C, a.2.rep) ≪≫
      (purePairs k C D).mapIso ((ρ_ a.1.rep).prod (λ_ a.2.rep)) ≪≫
      (ofFusionExteriorIso k C D).symm.app (X a)
  let p := (iso i ⊗ᵢ iso j) ≪≫ Functor.Monoidal.μIso F (X i) (X j)
  exact (Linear.homCongr k (iso l) p).finrank_eq.trans
    ((T.exteriorHomEquiv l.1.rep (i.1.rep ⊗ j.1.rep) l.2.rep
      (i.2.rep ⊗ j.2.rep)).finrank_eq.symm.trans Module.finrank_tensorProduct)

variable {k}
variable {G H : Type*} [Group G] [Group H]
    [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
    [Fintype (SimpleClass (FusionProduct k C D))]
    (γ : FusionGrading k C G) (δ : FusionGrading k D H)

/-- The degree of a simple exterior pair is the pair of its degrees. -/
def productGrading : FusionGrading k Q (G × H) where
  degree a := (γ.degree ((e).symm a).1, δ.degree ((e).symm a).2)
  mul_degree a b c hc := by
    obtain ⟨i,rfl⟩ := (e).surjective a
    obtain ⟨j,rfl⟩ := (e).surjective b
    obtain ⟨l,rfl⟩ := (e).surjective c
    change (fusionClassBasis k).repr ((fusionClassBasis k) _ * (fusionClassBasis k) _) _ ≠ 0 at hc
    rw [fusionClassBasis_mul_coeff, pairMultiplicity] at hc
    have nz : fusionMultiplicity k i.1.rep j.1.rep l.1.rep *
        fusionMultiplicity k i.2.rep j.2.rep l.2.rep ≠ 0 := by exact_mod_cast hc
    simp only [Equiv.symm_apply_apply, Prod.mk_mul_mk]
    apply Prod.ext
    · apply γ.mul_degree
      change (fusionClassBasis k).repr ((fusionClassBasis k) _ * (fusionClassBasis k) _) _ ≠ 0
      rw [fusionClassBasis_mul_coeff]
      exact_mod_cast left_ne_zero_of_mul nz
    · apply δ.mul_degree
      change (fusionClassBasis k).repr ((fusionClassBasis k) _ * (fusionClassBasis k) _) _ ≠ 0
      rw [fusionClassBasis_mul_coeff]
      exact_mod_cast right_ne_zero_of_mul nz

@[simp] theorem productGrading_degree (i : SimpleClass C) (j : SimpleClass D) :
    (productGrading γ δ).degree ((e) (i,j)) = (γ.degree i, δ.degree j) := by
  simp [productGrading]

/-- The sum of squared norms in bidegree `(g,h)` is the product of the sums
in degrees `g` and `h`. -/
theorem componentNorm_product (g : G) (h : H)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (t : ∀ j : SimpleClass D, j.rep ≅ (doubleDual D).obj j.rep)
    (w : ∀ l : SimpleClass Q, l.rep ≅ (doubleDual Q).obj l.rep) :
    (productGrading γ δ).componentNorm w (g,h) = γ.componentNorm s g * δ.componentNorm t h := by
  unfold FusionGrading.componentNorm
  rw [← (e).sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [productGrading_degree, squaredNorm_pair k i j (s i) (t j) w]
  by_cases hi : γ.degree i = g <;> by_cases hj : δ.degree j = h <;> simp [hi, hj]

end CatLib.Frobenius
