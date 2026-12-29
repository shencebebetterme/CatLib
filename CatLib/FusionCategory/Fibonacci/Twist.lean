/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 08:06:45 +08:00
-/
module

public import CatLib.FusionCategory.Fibonacci.GaloisOrbit
public import CatLib.FusionCategory.Center.Trace

/-! # Braided recognition of Fibonacci categories by the generator twist -/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci.Split
open CategoryTheory MonoidalCategory MonoidalPreadditive FusionCenter
open Category Limits BraidedCategory ChannelComparison
open scoped Classical goldenRatio
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
    [Category.{0} D] [FusionCategory ℂ D] [BraidedCategory D]

/-- Balancing on the generator channel singles out the crossing eigenvalue. -/
theorem primitive_by_twist (r : RibbonStructure C) (i : SimpleClass C)
    (d : fusionFPDim ℂ i.rep = φ) (S : Split i.rep) :
    IsPrimitiveRoot (twistScalar ℂ r i) 5 ∧ Admits i.rep (-(twistScalar ℂ r i ^ 2)) := by
  let t := twistScalar ℂ r i
  obtain ⟨D⟩ := S.data d
  obtain ⟨z,q,a,b⟩ := D.eigenvalues d
  have p := (D.primitive q).pow_eq_one
  have u : t ≠ 0 := by
    intro e
    have f := twistScalar_smul_id ℂ r i
    change t • _ = _ at f
    rw [e,zero_smul] at f
    exact id_nonzero i.rep (by simpa [← f] using (r.θ.app i.rep).hom_inv_id.symm)
  have v : S.tr ≠ 0 := by
    intro e
    exact id_nonzero i.rep (by simpa [e] using S.tr_mul.symm)
  have h : S.tr ≫ r.θ.hom.app (i.rep ⊗ i.rep) = r.θ.hom.app i.rep ≫ S.tr :=
    r.θ.hom.naturality S.tr
  rw [r.tensor,← twistScalar_smul_id ℂ,MonoidalCategory.tensorHom_def] at h
  simp only [Functor.id_obj,MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,id_whiskerRight,
    whiskerLeft_id,Linear.comp_smul,Linear.smul_comp,Category.comp_id,Category.id_comp,
    doubleBraiding,Iso.trans_hom,← Category.assoc,a,smul_smul] at h
  have eq : t * (-z)^2 = 1 := by
    apply mul_left_cancel₀ u
    unfold t
    linear_combination smul_left_injective ℂ v h
  have e : t = (-z)^3 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 ((D.primitive q).ne_zero (by decide)))
    rw [eq,← pow_add]
    exact p.symm
  have f : IsPrimitiveRoot t 5 := e.symm ▸ (D.primitive q).pow_of_coprime 3 (by decide)
  have g : -(t^2) = z := by
    rw [e,← pow_mul,show 3*2 = 5+1 by decide,pow_succ,p,one_mul,neg_neg]
  refine ⟨f,?_⟩
  change Admits i.rep (-(t^2))
  rw [g]
  refine ⟨D.scale.basis,?_,D.crosses a b⟩
  have hz : z ≠ 0 := by intro h; simp [h] at q
  rw [show -(z^2+1)/z = D.a from (div_eq_iff hz).mpr (by linear_combination -q)]
  exact D.recouples

theorem by_twist (r : RibbonStructure C) (i : SimpleClass C)
    (d : fusionFPDim ℂ i.rep = φ) (S : Split i.rep) :
    twistScalar ℂ r i ^ 5 = 1 ∧ Admits i.rep (-(twistScalar ℂ r i ^ 2)) :=
  (primitive_by_twist r i d S).imp_left IsPrimitiveRoot.pow_eq_one

theorem same_twist (r : RibbonStructure C) (s : RibbonStructure D)
    {i : SimpleClass C} {j : SimpleClass D}
    (v : Labels (obj i.rep)) (w : Labels (obj j.rep))
    (d : fusionFPDim ℂ i.rep = φ) (d' : fusionFPDim ℂ j.rep = φ)
    (S : Split i.rep) (T : Split j.rep) (e : twistScalar ℂ r i = twistScalar ℂ s j) :
    Nonempty (LinearBraidedEquivalence ℂ C D) := by
  obtain ⟨P,h,k⟩ := (by_twist r i d S).2
  have a := (by_twist s j d' T).2
  rw [← e] at a
  obtain ⟨Q,h',k'⟩ := a
  exact P.recognition Q v w false (Iso.refl _) (Iso.refl _) h h' k k'

end CatLib.Fibonacci.Split
