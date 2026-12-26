/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The components of a faithful grading of a fusion category have the same Frobenius–Perron
dimension.
-/
public import CatLib.TensorCategory.GradingSimple
public import CatLib.TensorCategory.RankBound

@[expose] public section
open CatLib
/-! # Frobenius–Perron dimensions of the components of a faithful grading -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k]

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [AdmitsFusion k C]

section Subcategory

variable (P : ObjectProperty C) [IsThickMonoidal P]

include k in
/-- The Frobenius–Perron dimension of an object of a fusion subcategory of a fusion category
is the Frobenius–Perron dimension of the underlying object. -/
theorem FPdim_fullSubcategory (X : P.FullSubcategory) : FPdim X = FPdim X.obj := by
  have := IsThickMonoidal.isFusion_fullSubcategory k P
  let _ := AdmitsLocallyFinite.toAbelian k C
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := P.FullSubcategory)
  obtain ⟨_, _⟩ := AdmitsLocallyFinite.exact_to_abelian k P.ι
  exact (FrobeniusPerron.FPdim_map_obj k k P.ι X).symm

/-- The Frobenius–Perron dimension of a fusion subcategory, computed in the ambient fusion
category: add up `FPdim(X) ^ 2` over the classes of simple objects `X` of the ambient category
that lie in the subcategory. -/
theorem FPdimCat_fullSubcategory [Fintype (SimpleClass C)]
    [DecidablePred fun a : SimpleClass C => P a.rep] [AdmitsFusion k P.FullSubcategory] :
    fusionGlobalFPDim (C := P.FullSubcategory) k =
      ∑ a : SimpleClass C, (if P a.rep then FPdim a.rep ^ 2 else 0) := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  obtain ⟨e, he⟩ := SimpleClass.exists_equiv_fullSubcategory k P
  have h1 : ∀ a : SimpleClass P.FullSubcategory, FPdim a.rep ^ 2 = FPdim (e a).1.rep ^ 2 :=
    fun a => by
      rw [FPdim_fullSubcategory k P a.rep, FrobeniusPerron.FPdim_eq_of_iso (he a).some]
  rw [fusionGlobalFPDim, finsum_congr h1,
    finsum_comp_equiv e (f := fun x : {a : SimpleClass C // P a.rep} => FPdim x.1.rep ^ 2),
    finsum_eq_sum_of_fintype, ← Finset.sum_filter,
    ← Finset.sum_subtype (Finset.univ.filter fun a : SimpleClass C => P a.rep)
      (fun a => by simp) (fun a => FPdim a.rep ^ 2)]

end Subcategory

namespace Grading

variable {G : Type*} [Group G] (γ : Grading G C) {deg : SimpleClass C → G}

omit [IsAlgClosed k] [AdmitsFusion k C] in
/-- Let `deg` give a degree of the representative of each class of simple objects.  If the
class `c` occurs in the product of the classes `a` and `b`, its degree is the product of their
degrees. -/
theorem eq_mul_of_fusionCoeff_ne_zero (hdeg : ∀ a, γ.component (deg a) a.rep)
    {a b c : SimpleClass C} (h : fusionMultiplicity k a.rep b.rep c.rep ≠ 0) :
    deg c = deg a * deg b := by
  have := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero h)
  obtain ⟨f, hf⟩ := exists_ne (0 : c.rep ⟶ a.rep ⊗ b.rep)
  exact γ.eq_of_hom_ne_zero (hdeg c) (γ.tensor_mem (hdeg a) (hdeg b)) hf

omit [IsAlgClosed k] in
include k in
/-- In a faithful grading of a fusion category every degree is the degree of a simple
object. -/
theorem exists_simpleClass_of_isFaithful (hγ : γ.IsFaithful)
    (hdeg : ∀ a, γ.component (deg a) a.rep) (h : G) : ∃ a : SimpleClass C, deg a = h := by
  obtain ⟨X, hX, hX0⟩ := hγ h
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  obtain ⟨a, ha⟩ := exists_finrank_out_ne_zero k hX0
  have := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero ha)
  obtain ⟨f, hf⟩ := exists_ne (0 : a.rep ⟶ X)
  exact ⟨a, γ.eq_of_hom_ne_zero (hdeg a) hX hf⟩

variable [Fintype (SimpleClass C)] [DecidableEq G]

include k in
/-- In a graded fusion category, adding up `FPdim(X) ^ 2` over the classes of simple objects
`X` of degree `g` gives the same number as adding it up over those of degree `deg a * g`, for
every class `a` of simple objects. -/
theorem sum_FPdim_sq_mul_left (hdeg : ∀ a, γ.component (deg a) a.rep) (a : SimpleClass C)
    (g : G) :
    ∑ b : SimpleClass C, (if deg b = g then FPdim b.rep ^ 2 else 0) =
      ∑ c : SimpleClass C, (if deg c = deg a * g then FPdim c.rep ^ 2 else 0) := by
  have hsplit := AdmitsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)
  have ha : (0 : ℝ) < FPdim a.rep :=
    lt_of_lt_of_le one_pos (FrobeniusPerron.one_le_FPdim k a.rep (Simple.not_isZero _))
  apply mul_left_cancel₀ ha.ne'
  have h1 : FPdim a.rep * ∑ b : SimpleClass C, (if deg b = g then FPdim b.rep ^ 2 else 0) =
      ∑ b : SimpleClass C, ∑ c : SimpleClass C, if deg b = g then
        (fusionMultiplicity k a.rep b.rep c.rep : ℝ) * FPdim b.rep * FPdim c.rep else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hb
    · rw [pow_two, ← mul_assoc, FrobeniusPerron.FPdim_out_mul_out k a b, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by ring
    · simp
  have h2 : FPdim a.rep *
      ∑ c : SimpleClass C, (if deg c = deg a * g then FPdim c.rep ^ 2 else 0) =
      ∑ c : SimpleClass C, ∑ b : SimpleClass C, if deg c = deg a * g then
        (fusionMultiplicity k a.rep b.rep c.rep : ℝ) * FPdim b.rep * FPdim c.rep else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with hc
    · rw [pow_two, ← mul_assoc, ← FrobeniusPerron.FPdim_dual_out k a,
        FrobeniusPerron.FPdim_out_mul_out k (SimpleClass.dual k a) c, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [SimpleClass.fusionCoeff_frobenius_of_split k hsplit a b c]
    · simp
  rw [h1, h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hN : fusionMultiplicity k a.rep b.rep c.rep = 0
  · simp [hN]
  · have hc := γ.eq_mul_of_fusionCoeff_ne_zero k hdeg hN
    have hiff : deg b = g ↔ deg c = deg a * g := by
      rw [hc]
      exact ⟨fun h => by rw [h], fun h => mul_left_cancel h⟩
    exact if_congr hiff rfl rfl

include k in
/-- In a faithful grading of a fusion category, the number got by adding up `FPdim(X) ^ 2`
over the classes of simple objects `X` of degree `g` does not depend on `g`. -/
theorem sum_FPdim_sq_eq_one (hγ : γ.IsFaithful) (hdeg : ∀ a, γ.component (deg a) a.rep)
    (g : G) :
    ∑ b : SimpleClass C, (if deg b = g then FPdim b.rep ^ 2 else 0) =
      ∑ b : SimpleClass C, (if deg b = 1 then FPdim b.rep ^ 2 else 0) := by
  obtain ⟨a, ha⟩ := γ.exists_simpleClass_of_isFaithful k hγ hdeg g
  have h := γ.sum_FPdim_sq_mul_left k hdeg a 1
  rw [ha, mul_one] at h
  exact h.symm

end Grading

end CatLib.TensorCategory
