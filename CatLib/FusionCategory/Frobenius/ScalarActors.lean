/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:55:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuadraticTower
public import CatLib.FusionCategory.Frobenius.LocalAdjointTower

/-! # The subcategory acting by copies of a fixed simple

In the signed table, the diagonal coefficient of a scalar action
is the dimension of the actor. Its contribution to the product of
a simple with its dual is therefore the square of that dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory FusionCenter IntrinsicSphericalization BalancedCover
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => simpleDimension C
local notation "M" => signedCoefficient C
local notation "I" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "δ" => fusionDualClass (C := C) ℂ

theorem signed_transpose (a i j : I) : M (δ a) j i = M a i j := by
  unfold signedCoefficient
  rw [sign_reciprocity C a i j false,sign_reciprocity C a i j true]

theorem signed_right_unit (a j : I) : M a (u) j = if a = j then 1 else 0 := by
  have zero (i : I) (h : i ≠ a) : (M a (u) i : ℂ) = 0 := by
    by_contra nz
    exact h (((B).occurs_unit_right (fusionClassBasis_unit ℂ) _ _).mp
      ((signed_weights C).support _ _ _ nz)).symm
  split
  · subst j
    have e := simpleDimension_product C a (u)
    rw [simpleDimension_unit,mul_one,Finset.sum_eq_single a] at e
    · have g : (M a (u) a : ℂ) = 1 := mul_right_cancel₀ ((signed_weights C).nonzero a)
        (e.symm.trans (one_mul _).symm)
      exact_mod_cast g
    · exact fun b _ h => by rw [zero b h,zero_mul]
    · simp
  · next h => exact_mod_cast zero j (Ne.symm h)

theorem signed_pair (a b : I) : M a b (u) = if δ a = b then 1 else 0 := by
  rw [← signed_transpose C a b (u),signed_right_unit]

/-- Frobenius reciprocity for the signed table at the diagonal. -/
theorem signed_square (x a : I) : M x (δ x) a = M a x x := by
  have h := signedCoefficient_assoc C (δ a) x (δ x) (u)
  have eq (i : I) : (δ i = δ x) = (i = x) :=
    propext (fusionDualClass_involutive (C := C) ℂ).injective.eq_iff
  simp only [signed_pair,eq,fusionDualClass_involutive (C := C) ℂ a,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,ite_true] at h
  rw [← h,signed_transpose]

theorem sum_diagonal (x : I) : ∑ a, (M a x x : ℂ) * d a = d x ^ 2 := by
  simp_rw [← signed_square]
  rw [← simpleDimension_product,simpleDimension_dual,pow_two]

def ActsByCopies (x a : I) := ∀ y, (B).Occurs a x y → y = x

theorem copies_mul {x a b z : I} (ha : ActsByCopies C x a) (hb : ActsByCopies C x b)
    (ab : (B).Occurs a b z) : ActsByCopies C x z := by
  intro y h
  obtain ⟨j,hj,e⟩ := ((B).occurs_assoc a b x y).mp ⟨z,ab,h⟩
  rw [hb j hj] at e
  exact ha y e

theorem copies_dim {x a : I} (h : ActsByCopies C x a) : (M a x x : ℂ) = d a := by
  apply mul_right_cancel₀ ((signed_weights C).nonzero x)
  rw [simpleDimension_product,Finset.sum_eq_single x]
  · intro j _ hj
    have eq : (M a x j : ℂ) = 0 := by
      by_contra nz
      exact hj (h j ((signed_weights C).support _ _ _ nz))
    rw [eq,zero_mul]
  · simp

/-- The maximal fusion subcategory whose simple actors take x to sums of x. -/
def scalarActors (x : I) : ClosedSimpleClasses ℂ C where
  mem a := ActsByCopies C x a ∧ ActsByCopies C x (δ a)
  unit := by
    have g : ActsByCopies C x (u) := fun y h =>
      (((B).occurs_unit_left (fusionClassBasis_unit ℂ) _ _).mp h).symm
    have e : δ (u) = u := by
      apply (B).basis.injective
      change (B).basis ((B).dual (u)) = (B).basis (u)
      have h : (B).basis (u) = 1 := fusionClassBasis_unit ℂ
      rw [← (B).anti_basis,h,map_one,MulOpposite.unop_one]
    exact ⟨g,by rwa [e]⟩
  dual a h := ⟨h.2,by rw [fusionDualClass_involutive]; exact h.1⟩
  mul a b z ha hb nz := by
    have e : (B).Occurs a b z := by
      rw [PositiveBasis.Occurs,coeff_eq]
      change (fusionMultiplicity ℂ a.rep b.rep z.rep : ℤ) ≠ 0
      exact_mod_cast nz
    exact ⟨copies_mul C ha.1 hb.1 e,copies_mul C hb.2 ha.2 (((B).occurs_dual _ _ _).mpr e)⟩

theorem scalar_mass (x : I) :
    ∑ a ∈ Finset.univ.filter (scalarActors C x).mem, (M a x x : ℂ) * d a =
      (scalarActors C x).categoricalDim := by
  let S := scalarActors C x
  let s := simpleDoubleDualIso (C := C) ℂ
  rw [S.categoricalDim_eq_sum s]
  simp_rw [norm_eq C s]
  rw [← Finset.sum_subtype _ (by simp : ∀ i, i ∈ Finset.univ.filter S.mem ↔ S.mem i)
    (fun i => d i ^ 2)]
  apply Finset.sum_congr rfl
  intro i hi
  have h : S.mem i := (Finset.mem_filter.mp hi).2
  rw [copies_dim C h.1,pow_two]

end CatLib.Frobenius.Tower
