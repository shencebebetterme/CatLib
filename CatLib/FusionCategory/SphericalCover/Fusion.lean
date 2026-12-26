/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The spherical cover of a fusion category has twice the global dimension; the global dimension
of a fusion category is cyclotomic.
-/
public import CatLib.FusionCategory.SphericalCover.Simples.Properties
public import CatLib.Modular.Cyclotomic
public import CatLib.TensorCategory.SphericalDimNeZero.Properties

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
open CatLib
/-!
# The global dimension of the spherical cover of a fusion category

Let `C` be a fusion category over an algebraically closed field `k` in which `2` is invertible.
No pivotal structure on `C` is assumed. The spherical cover `CatLib.TensorCategory.SphericalCover C` is a
fusion category (`CatLib.TensorCategory.SphericalCover.isFusion`), whose simple objects are the simple
objects of `C`, each with two structures (`CatLib.TensorCategory.SphericalCover.exists_simple_signObj`).

* `CatLib.TensorCategory.SphericalCover.globalDim_eq_two_mul`: its global dimension is twice that of `C`.
* `CatLib.TensorCategory.SphericalCover.globalDim_mem_maxCyclotomic`: in characteristic zero the global
  dimension of `C` lies in the maximal cyclotomic subfield of `k`. Twice it is the dimension of
  the spherical cover, which is a Gauss sum of the Drinfeld centre of the cover
  (`CatLib.TensorCategory.Center.gaussSum_pivotalTwist_one`), a modular category
  (`CatLib.TensorCategory.Center.isModular_pivotalTwist`), and Gauss sums of pre-modular categories
  are cyclotomic (`CatLib.TensorCategory.IsPremodular.gaussSum_mem_maxCyclotomic`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal

universe w v u

namespace CatLib.TensorCategory

namespace SphericalCover

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [AdmitsFusion k C]

/-- **The global dimension of the spherical cover.** Let `C` be a fusion category over an
algebraically closed field in which `2` is invertible. The global dimension of its spherical
cover is twice the global dimension of `C`: the simple objects of the cover are the simple
objects of `C`, each with two structures, and both have the squared norm of the simple object
of `C`. -/
theorem globalDim_eq_two_mul (h2 : (2 : k) ≠ 0) :
    globalDim k (SphericalCover C) = 2 * globalDim k C := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hP : AdmitsFusion k (SphericalCover C) := isFusion k h2
  obtain ⟨q, d, hN, hsimple, hsurj⟩ := exists_simple_signObj k h2 (C := C)
  have hC := @globalDim_eq_sum_of_complete k _ _ C _ _ _ _ _ _ (SimpleClass C) _
    (fun a => a.rep) (fun a => (a.repᘁ : C)) (fun _ => inferInstance) (fun _ => inferInstance) q
    (fun a b h => SimpleClass.eq_of_nonempty_rep_iso h)
    (fun X hX => SimpleClass.exists_iso_rep X hX) d d hN.leftTrace_id hN.rightTrace_id
  have hPdim := globalDim_eq_sum_of_complete k (signObj hN) (fun t => dualObj (signObj hN t))
    (signObj_injective hN h2) hsurj
    (dL := fun t => (if t.2 = true then (1 : k) else -1)⁻¹ * d t.1)
    (dR := fun t => (if t.2 = true then (1 : k) else -1) * d t.1)
    (fun t => leftTrace_frameObj hN t.1 _ _) (fun t => rightTrace_frameObj hN t.1 _ _)
  rw [hPdim, hC, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, if_false, inv_one, inv_neg_one]
  ring

/-- **The global dimension of a fusion category is cyclotomic.** Let `C` be a fusion category
over an algebraically closed field of characteristic zero. Its global dimension lies in the
maximal cyclotomic subfield: twice the global dimension is the dimension of the spherical cover
of `C`, a spherical fusion category, which is a Gauss sum of its Drinfeld centre, a modular
category. -/
theorem globalDim_mem_maxCyclotomic [CharZero k] : globalDim k C ∈ maxCyclotomic k := by
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  have hP : AdmitsFusion k (SphericalCover C) := isFusion k h2
  have hdim : ChosenPivotal.categoryDim k
      (fun a : SimpleClass (SphericalCover C) => a.rep) ≠ 0 :=
    ChosenPivotal.categoryDim_out_ne_zero k
  have hg := Center.gaussSum_pivotalTwist_one k hP hdim
  have hmod := Center.isModular_pivotalTwist k hP hdim
  have hmem := IsPremodular.gaussSum_mem_maxCyclotomic k hmod.1 1
  rw [hg, ← globalDim_eq_categoryDim, globalDim_eq_two_mul k h2] at hmem
  have h3 : (2 : k)⁻¹ ∈ maxCyclotomic k := Subfield.inv_mem _ (ofNat_mem (maxCyclotomic k) 2)
  have h4 := Subfield.mul_mem _ h3 hmem
  rwa [inv_mul_cancel_left₀ h2] at h4

end Fusion

end SphericalCover

end CatLib.TensorCategory
