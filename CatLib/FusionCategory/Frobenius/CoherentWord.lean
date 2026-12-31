/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:49:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FourEvaluations

/-! # The pentagon on four simple objects for a profinite word -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Cable
open CategoryTheory MonoidalCategory BraidedCategory ArtinBraid
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
  {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {A B D X Y Z : C}

variable {E : C} (s : System C κ) (f : FreePair)

def Pentagon (A B D E : C) : Prop :=
  (s.assoc f A B D).hom ▷ E ≫ (s.assoc f A (B ⊗ D) E).hom ≫ A ◁ (s.assoc f B D E).hom =
    (s.assoc f (A ⊗ B) D E).hom ≫ (s.assoc f A B (D ⊗ E)).hom

namespace Four
variable (t : Lift X κ)

include t in
theorem repeated (h : PentagonWord f) : Pentagon s f X X X X := by
  have e := congrArg (fun z => (t.op z).asHom ≫
    (α_ X X X).hom ▷ X ≫ (α_ X (X ⊗ X) X).hom ≫ X ◁ (α_ X X X).hom)
      (h.five pro u v w uv vw uw)
  conv_lhs at e => rw [pentagon]
  simp only [map_mul,End.mul_asHom,Category.assoc] at e
  have d := t.three s f
  rw [Category.assoc] at d
  rw [t.one s f,t.four s f,reassoc_of% (t.five s f),reassoc_of% d,
    reassoc_of% (t.two s f)] at e
  simpa only [Pentagon,System.assoc,System.iso,Iso.trans_hom,comp_whiskerRight,
    whiskerLeft_comp,Category.assoc] using e.symm

end Four

theorem Pentagon.retract (h : Pentagon s f X X X X)
    (a : Retract A X) (b : Retract B X) (d : Retract D X) (e : Retract E X) :
    Pentagon s f A B D E := by
  let p := ((a.r ⊗ₘ b.r) ⊗ₘ d.r) ⊗ₘ e.r
  let q := ((a.i ⊗ₘ b.i) ⊗ₘ d.i) ⊗ₘ e.i
  have r : q ≫ p = 𝟙 _ := by
    simp only [p,q,tensorHom_comp_tensorHom,Retract.retract,id_tensorHom_id]
  have l (x y z t : C) (a : X ⟶ x) (b : X ⟶ y) (d : X ⟶ z) (e : X ⟶ t) :
      (((a ⊗ₘ b) ⊗ₘ d) ⊗ₘ e) ≫ (s.assoc f x y z).hom ▷ t ≫
        (s.assoc f x (y ⊗ z) t).hom ≫ x ◁ (s.assoc f y z t).hom =
        (((a ⊗ₘ b) ⊗ₘ d) ⊗ₘ e) ≫ (s.assoc f (x ⊗ y) z t).hom ≫
          (s.assoc f x y (z ⊗ t)).hom := by
    rw [tensorHom_comp_whiskerRight_assoc,s.assoc_natural,← whiskerRight_comp_tensorHom_assoc,
      s.assoc_natural_assoc,tensorHom_comp_whiskerLeft,s.assoc_natural,
      ← whiskerLeft_comp_tensorHom,s.assoc_natural_assoc,s.assoc_natural]
    unfold Pentagon at h
    rw [reassoc_of% h]
  have z := congrArg (fun v => q ≫ v) (l _ _ _ _ a.r b.r d.r e.r)
  rw [← Category.assoc q,← Category.assoc q,r,Category.id_comp,Category.id_comp] at z
  exact z

theorem simple_pentagon (t : Four.Lift X κ) (d : Dominates X) (h : PentagonWord f)
    (A B D E : C) [Simple A] [Simple B] [Simple D] [Simple E] : Pentagon s f A B D E :=
  (Four.repeated s f t h).retract s f (d A).some (d B).some (d D).some (d E).some

end Cable


end CatLib.Frobenius.Growth
