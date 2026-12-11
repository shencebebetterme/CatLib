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
