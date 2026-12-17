/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:31:32 +08:00
-/
import CatLib.FusionCategory.Deformation.FunctorFormal
import CatLib.FusionCategory.Deformation.FunctorInfinitesimal

/-! # Deformations with arbitrary source and linear target -/

noncomputable section
open CategoryTheory MonoidalCategory Functor.LaxMonoidal CatLib CatLib.FirstOrder
open CatLib.DavydovYetter CatLib.DavydovYetter.TensorDeformation

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [Preadditive D] [MonoidalPreadditive D] (F : C ⥤ D) [F.Monoidal]
    (k : Type*) [CommRing k] [Linear k D] [MonoidalLinear k D]

example (a : F ⟶ F) : d₂ F k (d₁ F k a) = 0 := d₂_d₁ F k a

example (t : TwoCocycles F k) : (constantLift F).Monoidal := (deform k t).core.toMonoidal

example (t : TwoCocycles F k) (X Y : C) :
    tangent ((deform k t).core.μIso X Y).hom = t.val.atPair X Y := rfl

example (x : TensorDeformation F) : base x.core.εIso.hom = ε F := x.reduces_unit

example (x : TensorDeformation F) : deform k (x.cocycle k) = x :=
  (cocycleEquiv (F := F) k).symm_apply_apply x

example (x y : TensorDeformation F) :
    x.deformationClass k = y.deformationClass k ↔ x.Gauge y := class_eq_iff_gauge k x y

example : Quotient (gaugeSetoid (F := F) k) ≃ H2 F k := classEquiv k

example [Subsingleton (H2 F k)] (x : TensorDeformation F) :
    ∃ e : constantLift F ≅ constantLift F, (∀ X, base (e.hom.app X) = 𝟙 (F.obj X)) ∧
      x.Intertwines (deform k 0) e := rigidity_of_subsingleton_H2 k x _

#print axioms CatLib.FirstOrder.liftIso
#print axioms d₂_d₁
#print axioms reduces_unit
#print axioms cocycleEquiv
#print axioms intertwines_iff
#print axioms classEquiv
#print axioms rigidity_of_subsingleton_H2

section FormalLifts

example {X Y : FormalSeries D} (f : X ⟶ Y) :
    IsIso f ↔ IsIso (FormalSeries.coeff f 0) := FormalSeries.isIso_iff_coeff_zero f

example (x : FormalDeformation F) (a : ℕ → (F ⟶ F)) (ha : a 0 = 𝟙 F)
    {n : ℕ} (hp : 0 < n) (hn : x.SolvesMod a n) :
    x.obstructionClass k a ha hn = 0 ↔
      ∃ b, (∀ i < n, b i = a i) ∧ x.SolvesMod b (n+1) :=
  x.obstructionClass_eq_zero_iff k a ha hp hn

example [Subsingleton (H2 F k)] (x : FormalDeformation F) :
    ∃ e : formalLift F ≅ formalLift F, (∀ X, FormalSeries.coeff (e.hom.app X) 0 = 𝟙 (F.obj X)) ∧
      x.Trivializes e := x.rigidity_of_subsingleton_H2 k

#print axioms FormalSeries.isIso_iff_coeff_zero
#print axioms tensorDefect_identity
#print axioms FormalDeformation.obstruction_closed
#print axioms FormalDeformation.obstructionClass_eq_zero_iff
#print axioms FormalDeformation.rigidity_of_subsingleton_H2

end FormalLifts
