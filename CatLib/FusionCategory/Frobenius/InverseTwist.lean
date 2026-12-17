/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:17:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GradedTwist

/-! # Integral inverse twists for the reversed tensor factor -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter FusionMultiplicity FusionMultiplicity.Rules
open FusionTree FusionTree.Exterior
open scoped NNReal Classical
attribute [local instance] RigidForm.fusion RigidForm.rigid line_simple FusionCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} (P : N.RigidForm ℂ) [BraidedCategory P.Space] {cup cap : I → ℂˣ}
    {d : FusionTree I × FusionTree I → ℕ} {l : Lattice ℂ P.line d}
    {p : PivotalStructure P.Space} {δ : ℂ} {w : AbsoluteValue ℂ ℝ≥0}
    (h : WordLattice p δ (BraidCoordinates.moves P cup cap) w l)


include h

theorem twist_leaf_inv (r : RibbonStructure P.Space) (u : I) :
    l.sizes w (leaf u) (leaf u) (r.θ.inv.app (P.line u)) ≤ 1 := by
  let := SimpleClass.fintype ℂ P.Space
  let i := SimpleClass.of (P.line u)
  let f := SimpleClass.repOfIso (P.line u)
  let z := twistScalar ℂ r i
  obtain ⟨n,hn,eq⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (twistScalar_isOfFinOrder ℂ r i (Vafa.simpleTwist_isOfFinOrder ℂ r i))
  have nz : z ≠ 0 := by
    intro hz
    change z ^ n = 1 at eq
    rw [hz,zero_pow hn.ne'] at eq
    exact zero_ne_one eq
  have he : r.θ.inv.app (P.line u) = z⁻¹ • 𝟙 (P.line u) := by
    apply (cancel_epi f.hom).mp
    apply (cancel_epi (r.θ.app i.rep).hom).mp
    have e : (r.θ.app i.rep).hom ≫ f.hom = f.hom ≫ (r.θ.app (P.line u)).hom :=
      (r.θ.hom.naturality f.hom).symm
    erw [← Category.assoc,e,Category.assoc,Iso.app_hom,Iso.hom_inv_id_app,
      Linear.comp_smul,Category.comp_id,Linear.comp_smul]
    erw [Iso.app_hom,← twistScalar_smul_id ℂ r i,Linear.smul_comp,Category.id_comp,smul_smul,
      inv_mul_cancel₀ nz,one_smul]
  have hz : w z⁻¹ ≤ 1 := by
    apply (pow_le_pow_iff_left₀ (by simp) (by simp) hn.ne').mp
    rw [← map_pow,inv_pow,eq,inv_one,map_one,one_pow]
  rw [he,Lattice.sizes,basisSize.smul]
  exact mul_le_one' hz (h.id (leaf u))

theorem twist_inv (r : RibbonStructure P.Space) (s : FusionTree I) :
    l.sizes w s s (r.θ.inv.app (s.obj P.line)) ≤ 1 := by
  induction s with
  | leaf u => exact twist_leaf_inv P h r u
  | node s t ih it =>
    let X := s.obj P.line
    let Y := t.obj P.line
    have e : r.θ.inv.app (X ⊗ Y) = (r.θ.inv.app X ⊗ₘ r.θ.inv.app Y) ≫ (doubleBraiding X Y).inv := by
      apply (cancel_epi (r.θ.app (X ⊗ Y)).hom).mp
      rw [Iso.app_hom,Iso.hom_inv_id_app,r.tensor,Category.assoc,← Category.assoc
        (r.θ.hom.app X ⊗ₘ r.θ.hom.app Y),tensorHom_comp_tensorHom,Iso.hom_inv_id_app,
        Iso.hom_inv_id_app,id_tensorHom_id,Category.id_comp,Iso.hom_inv_id]
    change l.sizes w (node s t) (node s t) (r.θ.inv.app (X ⊗ Y)) ≤ 1
    rw [e]
    have b := crossings P h
    exact (h.comp (node s t) (node s t) (node s t) _ _).trans (mul_le_one'
      ((h.tensor s s t t _ _).trans (mul_le_one' ih it))
      ((h.comp (node s t) (node t s) (node s t) _ _).trans
        (mul_le_one' (b.inv t s) (b.inv s t))))

end CatLib.Frobenius.BraidCoordinates
