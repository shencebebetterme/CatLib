/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 02:47:13 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.CentralInduction

/-! # Detecting centrality by free induction

The local and induced objects of `Z(C_A)` centralize one another. Inserting
the algebra unit into the free factor reduces the monodromy to
`c_{M,X}⁻¹ c_{M,X} = id`. See DMNO, Theorem 3.20.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralCondensation
open CategoryTheory MonoidalCategory BraidedCategory MonObj Limits RightModules
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  (A : C) [MonObj A] [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  (X : C) (N : RightModules A)

/-- Inserting the algebra unit identifies `X ⊗ UN ≅ U(Ind(X) ⊗_A N)`. -/
def inductionTensorIso : X ⊗ N.A ≅ (((induction A).obj X).1 ⊗ N).A :=
  (rightModuleMonad A).forget.mapIso
    (freeTensorIso A X N ≪≫ whiskerRightIso ((inductionForgetIso A).app X).symm N)

theorem inductionTensorIso_hom :
    (inductionTensorIso A X N).hom =
      (rightModuleMonad A).η.app X ▷ N.A ≫ tensorQuotient (((induction A).obj X).1) N := by
  let v := ((inductionForgetIso A).app X).inv
  change (freeTensorIso A X N).hom.f ≫ (v ▷ N).f = _
  rw [freeTensorIso_hom, Category.assoc]
  have nat := (Functor.LaxMonoidal.μ_natural_left (rightModuleMonad A).forget v N).symm
  simp only [forget_tensorator] at nat
  erw [nat]

  have idem : v.f = 𝟙 (X ⊗ A) := rfl
  change _ ≫ v.f ▷ N.A ≫ _ = _
  erw [idem, id_whiskerRight, Category.id_comp]
  rfl

/-- On the inserted free generator, the induced half-braiding is `c_{N,X}⁻¹`. -/
@[reassoc] theorem inductionTensorIso_crossing :
    (inductionTensorIso A X N).hom ≫ ((((induction A).obj X).2.β N).hom).f =
      (β_ N.A X).inv ≫ N.A ◁ (rightModuleMonad A).η.app X ≫
        tensorQuotient N (((induction A).obj X).1) := by
  let Y := (@Center.ofBraided C _ _ (reverseBraiding C)).obj X
  let e := (rightModuleMonad (centralAlgebra A).X).η.app Y
  have un : e.f = (rightModuleMonad A).η.app X := by
    change (((ρ_ Y).inv ≫ Y ◁ η[(centralAlgebra A).X]) : Y ⟶ _).f = _
    simp only [Center.comp_f, Center.rightUnitor_inv_f, Center.whiskerLeft_f]
    change (ρ_ X).inv ≫ X ◁ (𝟙 _ ≫ η[A]) = (ρ_ X).inv ≫ X ◁ η[A]
    rw [Category.id_comp]
  rw [inductionTensorIso_hom, Category.assoc]
  change _ ≫ tensorQuotient (underlying A ((freeLocalLift A).obj X).obj) N ≫
    (crossing A ((freeLocalLift A).obj X) N).f = _
  rw [quotient_crossing, ← un]
  exact e.comm_assoc N.A _

/-- An induced object and a local module in `Z(C_A)` have trivial double braiding. -/
theorem induction_centralizes_local [LeftRigidCategory (RightModules A)] (M : LocalModules A) :
    Centralizes ((induction A).obj X) ((LocalModules.centerEmbedding A).obj M) := by
  apply Center.ext
  apply Monad.Algebra.Hom.ext
  apply (cancel_epi (inductionTensorIso A X M.obj).hom).mp
  change _ ≫ ((((induction A).obj X).2.β M.obj).hom.f ≫
    (localCrossing M.obj ((induction A).obj X).1 M.property).f) = _ ≫ 𝟙 _
  erw [inductionTensorIso_crossing_assoc, tensorQuotient_localCrossing,
    braiding_naturality_right_assoc, Iso.inv_hom_id_assoc, Category.comp_id, inductionTensorIso_hom]

/-- Right insertion identifies `UN ⊗ X ≅ U(N ⊗_A Ind(X))`. -/
def tensorInductionIso : N.A ⊗ X ≅ (N ⊗ ((induction A).obj X).1).A :=
  β_ N.A X ≪≫ inductionTensorIso A X N ≪≫
    (rightModuleMonad A).forget.mapIso (((induction A).obj X).2.β N)

theorem tensorInductionIso_hom : (tensorInductionIso A X N).hom =
    N.A ◁ (rightModuleMonad A).η.app X ≫ tensorQuotient N (((induction A).obj X).1) := by
  change (β_ N.A X).hom ≫ (inductionTensorIso A X N).hom ≫ _ = _
  erw [inductionTensorIso_crossing, Iso.hom_inv_id_assoc]

variable (W : Center (RightModules A))
  (hW : ∀ Y, Centralizes ((induction A).obj Y) W)

include hW in
/-- Centrality with `Ind(X)` determines the crossing with a free generator. -/
theorem tensorInductionIso_crossing :
    (tensorInductionIso A X W.1).hom ≫ (W.2.β ((induction A).obj X).1).hom.f =
      (β_ W.1.A X).hom ≫ (inductionTensorIso A X W.1).hom := by
  have h := congrArg (fun f => f.f.f) (hW X)
  change (((induction A).obj X).2.β W.1).hom.f ≫ (W.2.β ((induction A).obj X).1).hom.f = 𝟙 _ at h
  change ((β_ W.1.A X).hom ≫ (inductionTensorIso A X W.1).hom ≫ _) ≫ _ = _
  erw [Category.assoc, Category.assoc, h, Category.comp_id]

include hW in
/-- Commuting with the induced objects forces every crossing of `W` to descend
from `c_{UW,UN}`, by naturality in the free presentation of `N`. -/
theorem quotient_crossing_of_centralizes :
    tensorQuotient W.1 N ≫ (W.2.β N).hom.f =
      (β_ W.1.A N.A).hom ≫ tensorQuotient N W.1 := by
  let T := rightModuleMonad A
  let L := ((induction A).obj N.A).1
  let i := T.η.app N.A
  let p : L ⟶ N := ((inductionForgetIso A).app N.A).hom ≫ T.adj.counit.app N
  have ip : i ≫ p.f = 𝟙 _ := by
    change i ≫ 𝟙 _ ≫ T.map (𝟙 N.A) ≫ N.a = 𝟙 _
    rw [Category.id_comp, T.map_id, Category.id_comp]
    exact N.unit
  have left : p.f ▷ W.1.A ≫ tensorQuotient N W.1 = tensorQuotient L W.1 ≫ (p ▷ W.1).f := by
    have eq := Functor.LaxMonoidal.μ_natural_left T.forget p W.1
    simp only [T, forget_tensorator] at eq
    exact eq
  have right : W.1.A ◁ p.f ≫ tensorQuotient W.1 N = tensorQuotient W.1 L ≫ (W.1 ◁ p).f := by
    have eq := Functor.LaxMonoidal.μ_natural_right T.forget W.1 p
    simp only [T, forget_tensorator] at eq
    exact eq
  have gen : W.1.A ◁ i ≫ tensorQuotient W.1 L ≫ (W.2.β L).hom.f =
      (β_ W.1.A N.A).hom ≫ i ▷ W.1.A ≫ tensorQuotient L W.1 := by
    have eq := tensorInductionIso_crossing A N.A W hW
    rw [tensorInductionIso_hom, inductionTensorIso_hom, Category.assoc] at eq
    exact eq
  have nat := congrArg Monad.Algebra.Hom.f (W.2.naturality p)
  change (W.1 ◁ p).f ≫ (W.2.β N).hom.f = (W.2.β L).hom.f ≫ (p ▷ W.1).f at nat
  calc
    _ = W.1.A ◁ i ≫ W.1.A ◁ p.f ≫ tensorQuotient W.1 N ≫ (W.2.β N).hom.f := by
      rw [← whiskerLeft_comp_assoc, ip, whiskerLeft_id, Category.id_comp]
    _ = (β_ W.1.A N.A).hom ≫ i ▷ W.1.A ≫ tensorQuotient L W.1 ≫ (p ▷ W.1).f := by
      rw [reassoc_of% right, nat, reassoc_of% gen]
    _ = _ := by rw [← left, ← comp_whiskerRight_assoc, ip, id_whiskerRight, Category.id_comp]

include hW in
/-- A central object commuting with all `Ind(X)` has local underlying action. -/
theorem local_of_centralizes : IsLocalModule A W.1 := by
  let I := 𝟙_ (RightModules A)
  have h := congrArg (· ≫ (λ_ W.1).hom.f) (quotient_crossing_of_centralizes A I W hW)
  change (tensorQuotient W.1 I ≫ (W.2.β (𝟙_ _)).hom.f) ≫ _ = _ at h
  rw [FusionCenter.halfBraiding_unit] at h
  change (tensorQuotient W.1 I ≫ (ρ_ W.1).hom.f ≫ (λ_ W.1).inv.f) ≫ _ =
    ((β_ W.1.A A).hom ≫ tensorQuotient I W.1) ≫ _ at h
  have id := congrArg Monad.Algebra.Hom.f (λ_ W.1).inv_hom_id
  change (λ_ W.1).inv.f ≫ (λ_ W.1).hom.f = 𝟙 _ at id
  simp only [I, Category.assoc, id, Category.comp_id, LocalModules.quotient_rightUnitor,
    LocalModules.quotient_leftUnitor] at h
  change ((β_ W.1.A A).hom ≫ (β_ A W.1.A).hom) ≫ W.1.a = W.1.a
  rw [Category.assoc]
  exact h.symm

/-- The essential image of `C_A⁰ → Z(C_A)` is the Müger centralizer of free
induction. The witness is the original module of `W` with its induced locality proof. -/
theorem local_essImage_iff [LeftRigidCategory (RightModules A)] (W : Center (RightModules A)) :
    (LocalModules.centerEmbedding A).essImage W ↔ ∀ Y, Centralizes ((induction A).obj Y) W := by
  constructor
  · rintro ⟨M, ⟨e⟩⟩ Y
    exact (induction_centralizes_local A Y M).of_mono_right e.inv
  · intro h
    let M : LocalModules A := ⟨W.1, local_of_centralizes A W h⟩
    let f : (LocalModules.centerEmbedding A).obj M ⟶ W := ⟨𝟙 _, fun N => by
      change 𝟙 W.1 ▷ N ≫ (W.2.β N).hom = localCrossing W.1 N M.property ≫ N ◁ 𝟙 W.1
      rw [id_whiskerRight, Category.id_comp, whiskerLeft_id, Category.comp_id]
      apply Monad.Algebra.Hom.ext
      apply (cancel_epi (tensorQuotient W.1 N)).mp
      exact (quotient_crossing_of_centralizes A N W h).trans (tensorQuotient_localCrossing _ _ M.property).symm⟩
    let : IsIso f.f := by change IsIso (𝟙 W.1); infer_instance
    exact ⟨M, ⟨Center.isoMk f⟩⟩

end CatLib.CentralCondensation
