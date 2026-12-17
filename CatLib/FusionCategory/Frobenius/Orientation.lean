/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:29:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RibbonPairings
public import CatLib.FusionCategory.Frobenius.VacuumPairings
public import CatLib.FusionCategory.Center.Trace

/-! # Reversing a simple strand

The operation on caps is involutive by balancing. This gives a sign on
a self-dual simple, with the same sign on cups.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Orientation
open CategoryTheory MonoidalCategory BraidedCategory FusionCenter PivotalTransport Semisimple
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C) {X Y : C}

def transpose (f : Y ⊗ X ⟶ 𝟙_ C) : X ⊗ Y ⟶ 𝟙_ C :=
  r.θ.hom.app X ▷ Y ≫ (β_ X Y).hom ≫ f

theorem transpose_twice (f : Y ⊗ X ⟶ 𝟙_ C) :
    transpose r (transpose r f) = f := by
  have e := r.θ.hom.naturality f
  change f ≫ r.θ.hom.app (𝟙_ C) = r.θ.hom.app (Y ⊗ X) ≫ f at e
  rw [twist_tensorUnit,r.tensor] at e
  change f ≫ 𝟙 (𝟙_ C) = _ at e
  rw [Category.comp_id] at e
  let t (Z : C) : Z ⟶ Z := r.θ.hom.app Z
  change t Y ▷ X ≫ (β_ Y X).hom ≫ t X ▷ Y ≫ (β_ X Y).hom ≫ f = f
  rw [braiding_naturality_left_assoc,braiding_naturality_left_assoc,
    braiding_naturality_right_assoc,← tensorHom_def_assoc]
  simp only [doubleBraiding,Iso.trans_hom,Category.assoc] at e
  exact e.symm

theorem transpose_smul (c : ℂ) (f : Y ⊗ X ⟶ 𝟙_ C) :
    transpose r (c • f) = c • transpose r f := by simp only [transpose,Linear.comp_smul]

@[instance_reducible] def reverse (a : ExactPairing X Y) : ExactPairing Y X := (turn r a).backward

theorem reverse_eval (a : ExactPairing X Y) :
    (reverse r a).evaluation' = transpose r a.evaluation' := rfl

omit [BraidedCategory C] in
theorem compare [Simple Y] (a b : ExactPairing X Y) :
    ∃ c : ℂ, b.evaluation' = c • a.evaluation' ∧ a.coevaluation' = c • b.coevaluation' := by
  let t := rightDualIso b a
  let c := simpleScalar ℂ Y t.hom
  have he : t.hom = c • 𝟙 Y := (simpleScalar_smul_id ℂ t.hom).symm
  have h1 : t.hom ▷ X ≫ a.evaluation' = b.evaluation' := rightDualIso_evaluation b a
  have h2 : b.coevaluation' ≫ X ◁ t.hom = a.coevaluation' := rightDualIso_coevaluation b a
  rw [he,MonoidalLinear.smul_whiskerRight,id_whiskerRight,Linear.smul_comp,Category.id_comp] at h1
  rw [he,MonoidalLinear.whiskerLeft_smul,whiskerLeft_id,Linear.comp_smul,Category.comp_id] at h2
  exact ⟨c,h1.symm,h2.symm⟩

def Compatible (a : ExactPairing X Y) (b : ExactPairing Y X) : Prop :=
  ∃ c : ℂ, c^2 = 1 ∧ b.evaluation' = c • transpose r a.evaluation'

theorem compatible_reverse (a : ExactPairing X Y) : Compatible r a (reverse r a) :=
  ⟨1,one_pow _,(one_smul ℂ _).symm⟩

theorem Compatible.symm {a : ExactPairing X Y} {b : ExactPairing Y X}
    (h : Compatible r a b) : Compatible r b a := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,?_⟩
  rw [h,transpose_smul,transpose_twice,smul_smul,← pow_two,hc,one_smul]

theorem compatible_self [Simple X] (a : ExactPairing X X) : Compatible r a a := by
  obtain ⟨c,hc,-⟩ := compare (reverse r a) a
  rw [reverse_eval] at hc
  refine ⟨c,?_,hc⟩
  apply smul_left_injective ℂ (BraidCoordinates.nonzero_pair a).2
  have h := congrArg (transpose r) hc
  rw [transpose_smul,transpose_twice] at h
  rw [h,smul_smul,← pow_two] at hc
  simpa only [one_smul] using hc.symm

theorem Compatible.both [Simple X] [Simple Y]
    {a : ExactPairing X Y} {b : ExactPairing Y X} (h : Compatible r a b) :
    ∃ c : ℂ, c^2 = 1 ∧ b.evaluation' = c • (reverse r a).evaluation' ∧
      b.coevaluation' = c • (reverse r a).coevaluation' := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨d,hd,hd'⟩ := compare (reverse r a) b
  rw [reverse_eval] at hd
  have e : d = c :=
    smul_left_injective ℂ (BraidCoordinates.nonzero_pair (reverse r a)).2 (hd.symm.trans h)
  subst d
  refine ⟨c,hc,h,?_⟩
  rw [hd',smul_smul,← pow_two,hc,one_smul]

end CatLib.Frobenius.Orientation
