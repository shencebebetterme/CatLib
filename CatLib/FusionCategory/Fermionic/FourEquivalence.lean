/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:55:36 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Klein
public import CatLib.FusionCategory.Fermionic.Phases
public import CatLib.FusionCategory.Witt.FermionAnisotropy

/-! # Central charge classifies dimension-four categories containing a fermion -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable {B : SuperWitt.Model ℂ} {X Y Z : Witt.Model ℂ}

open AbelianThreeCocycle PointedBraiding GradedVec

/-- At trivial charge, the two remaining lines are bosons. -/
theorem klein_presentation (x : FermionicFour X 1) :
    ∃ (G : Type) (_ : CommGroup G) (_ : Finite G) (v : cocycles G ℂˣ) (e : Klein ≃* G),
      letI := twistedBraiding v.property
      Nonempty (LinearBraidedEquivalence ℂ (Vec v) X.C) ∧
      ∀ b, (v.val.2 (e b) (e b) : ℂ) = if b = mark then -1 else 1 := by
  let := SimpleClass.fintype ℂ X.C
  let := FusionCategory.simpleUnit (C := X.C) ℂ
  obtain ⟨r,hr,z⟩ := x.ribbon
  obtain ⟨V,hV⟩ := x.fermion
  let := hV.simple
  let f := SimpleClass.of V
  have hf : IsFermion f.rep := transport hV (SimpleClass.repOfIso V)
  obtain ⟨⟨a,au,af⟩,all⟩ := off_lines_all (X := X) hr x.dim f hf
  have t (i : SimpleClass X.C) : twistScalar ℂ r i = if i = f then -1 else 1 := by
    split
    · subst i
      exact smul_left_injective ℂ (id_nonzero f.rep)
        ((twistScalar_smul_id ℂ r f).trans (ModularHeight.fermion_twist hr hf))
    next h =>
      by_cases hi : i = fusionUnitClass ℂ
      · rw [hi,twistScalar_vacuum]
      exact (all i hi h).trans z
  have pt := pointed_of_twist_square hr (r.isModular_iff_isMugerNondegenerate.mpr X.nd)
    (fun i => by rw [t]; split <;> norm_num)
  let l := simpleClassEquivTensorUnits pt
  have card : Nat.card (Skeleton X.C)ˣ = 4 := by
    rw [← Nat.card_congr l,Nat.card_eq_fintype_card]
    exact_mod_cast (((pointed_iff_globalFPDim_eq_rank ℂ).mp pt).symm.trans x.dim)
  have unit : l (fusionUnitClass ℂ) = 1 := Units.ext
    (toSkeleton_eq_toSkeleton_iff.mpr ⟨fusionUnitClassRepIso ℂ⟩)
  have ff : l f * l f = 1 := by
    apply Units.ext
    simp only [l,Units.val_mul,simpleClassEquivTensorUnits_val,← Skeleton.toSkeleton_tensorObj]
    exact toSkeleton_eq_toSkeleton_iff.mpr hf.square
  have nf : f ≠ fusionUnitClass ℂ := fun e => hf.ne_unit ⟨eqToIso (congrArg SimpleClass.rep e) ≪≫
    fusionUnitClassRepIso ℂ⟩
  let := PointedFusionCategory.ofExisting ℂ X.C pt
  let := finiteUnits ℂ X.C
  have form (g : (Skeleton X.C)ˣ) : ((fusionForm ℂ X.C).q g : ℂ) =
      @ite ℂ (g = l f) (Classical.propDecidable _) (-1) 1 := by
    obtain ⟨i,rfl⟩ := l.surjective g
    simp only [l.injective.eq_iff]
    rw [← t]
    let inv := pt i.rep inferInstance
    let := (inv.tensor inv).simple
    let e : i.rep ≅ PointedBraiding.rep (l i) := (fromSkeletonToSkeletonIso _).symm
    exact smul_left_injective ℂ (id_nonzero (i.rep ⊗ i.rep))
      ((self_spec_of_iso (hasScalarEnd_unit ℂ (C := X.C)) e).symm.trans
        (hr.self_braiding_eq_twist i (fusionFPDim_rep_of_invertible ℂ i inv)))
  obtain ⟨e,he⟩ := klein_form (fusionForm ℂ X.C) card (l f) (l a) ff
    (unit ▸ l.injective.ne nf) (unit ▸ l.injective.ne au) (l.injective.ne af) form
  obtain ⟨G,gp,fin,v,⟨E⟩⟩ := PointedFusionCategory.exists_braidedGradedEquivalence ℂ X.C
  let := twistedBraiding v.property
  obtain ⟨u,h⟩ := fusionForm_of_presentation v E
  refine ⟨G,gp,fin,v,e.trans u.symm,⟨E⟩,fun b => ?_⟩
  rw [h,MulEquiv.trans_apply,u.apply_symm_apply,he]

theorem four_equivalence {a : ℂ} (x : FermionicFour X a) (y : FermionicFour Y a) :
    Nonempty (LinearBraidedEquivalence ℂ X.C Y.C) := by
  by_cases h : a = 1
  · subst a
    obtain ⟨G,gp,fg,v,e,⟨E⟩,t⟩ := klein_presentation x
    obtain ⟨H,hp,fh,w,f,⟨F⟩,s⟩ := klein_presentation y
    let := twistedBraiding v.property
    let := twistedBraiding w.property
    let u := e.symm.trans f
    have m (a : G) : v.val.2 a a = w.val.2 (u a) (u a) := by
      obtain ⟨b,rfl⟩ := e.surjective a
      apply Units.ext
      simp only [u,MulEquiv.trans_apply,e.symm_apply_apply,t,s]
    exact ⟨E.symm.trans ((equivalenceOfIsometry v w u m).trans F)⟩
  exact anisotropic_unique (x.class_eq y) (x.anisotropic h) (y.anisotropic h)

end CatLib.Fermionic
