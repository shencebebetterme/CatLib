module

public import CatLib.FusionCategory.Center.RelativeInduction
public import CatLib.FusionCategory.Center.RelativeSupported

/-! # The adjunction for relative central induction

For a fusion subcategory, a map from a relative central object to `V`
extends to the partial induction end by its crossings on the subcategory.
Evaluation at the tensor unit recovers the map.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped Classical
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)] {S : ClosedSimpleClasses k C}
attribute [local instance] Abelian.hasFiniteBiproducts
variable (X : RelativeCenter S.property.ι) {V : C} (f : X.1 ⟶ V)

/-- Extend the crossing followed by a map by zero on complementary simple classes. -/
def relativeFamily : tensorLeft X.1 ⟶ tensorRight V :=
  (natTransSimpleEquiv k _ _).symm (fun i => if h : S.mem i then
    (X.2.β ⟨i.rep, (S.simple_rep i).mpr h⟩).hom ≫ i.rep ◁ f else 0)

theorem relativeFamily_rep (i : SimpleClass C) :
    (relativeFamily X f).app i.rep = if h : S.mem i then
      (X.2.β ⟨i.rep, (S.simple_rep i).mpr h⟩).hom ≫ i.rep ◁ f else 0 :=
  congrFun ((natTransSimpleEquiv k _ _).apply_symm_apply _) i

theorem relativeFamily_supported (U : S.Category) :
    (relativeFamily X f).app U.obj = (X.2.β U).hom ≫ U.obj ◁ f := by
  apply map_ext_simple k (tensorLeft X.1)
  intro i a
  by_cases ha : a = 0
  · simp [ha]
  have hi := U.property i ⟨a,ha⟩
  let I : S.Category := ⟨i.rep,(S.simple_rep i).mpr hi⟩
  let g : I ⟶ U := S.property.homMk a
  have h := X.2.naturality g
  change X.1 ◁ a ≫ (X.2.β U).hom = (X.2.β I).hom ≫ a ▷ X.1 at h
  rw [(relativeFamily X f).naturality, relativeFamily_rep, dite_eq_left hi]
  change ((X.2.β I).hom ≫ i.rep ◁ f) ≫ a ▷ V = X.1 ◁ a ≫ (X.2.β U).hom ≫ U.obj ◁ f
  rw [← Category.assoc (X.1 ◁ a), h, Category.assoc, Category.assoc, whisker_exchange]

/-- The extended family vanishes on the complement of the support projector. -/
theorem relativeFamily_projector (U : C) :
    (relativeFamily X f).app U ≫ (simpleSupportProjector k S.mem).app U ▷ V =
      (relativeFamily X f).app U := by
  let n := relativeFamily X f
  have h : n ≫ Functor.whiskerRight (simpleSupportProjector k S.mem) (tensorRight V) = n := by
    apply (natTransSimpleEquiv k _ _).injective
    funext i
    change n.app i.rep ≫ (simpleSupportProjector k S.mem).app i.rep ▷ V = n.app i.rep
    rw [relativeFamily_rep, simpleSupportProjector_rep]
    split <;> simp_all
  exact congrArg (fun a : tensorLeft X.1 ⟶ tensorRight V => a.app U) h

/-- The underlying map to the absolute end representing the family extended by zero. -/
def relativeLift : X.1 ⟶ inductionEnd V := (inductionEndEquiv k _ _).symm (relativeFamily X f)

theorem relativeLift_evaluation (U : C) :
    relativeLift X f ▷ U ≫ (endEvaluation k V).app U = (relativeFamily X f).app U := by
  rw [← inductionEndEquiv_app, relativeLift, Equiv.apply_symm_apply]

theorem relativeLift_projector : relativeLift X f ≫ (relativeInductionProjector k S V).f =
    relativeLift X f := by
  apply (inductionEndEquiv k _ _).injective
  ext U
  change (inductionEndEquiv k _ V (relativeLift X f ≫ inductionIndexMap k V (simpleSupportProjector k S.mem))).app U = _
  rw [inductionEndEquiv_app, comp_whiskerRight, Category.assoc, inductionIndexMap_evaluation,
    ← Category.assoc, relativeLift_evaluation, relativeFamily_projector, inductionEndEquiv_app, relativeLift_evaluation]

theorem relativeLift_comm (T : S.Category) :
    relativeLift X f ▷ T.obj ≫ ((centralInductionObj k V).2.β T.obj).hom =
      (X.2.β T).hom ≫ T.obj ◁ relativeLift X f := by
  apply (leftEndEquiv k _ T.obj V).injective
  apply (natTransSimpleEquiv k _ _).injective
  funext j
  let U := j.rep
  let g := relativeLift X f
  let ev := endEvaluation k V
  let c := ((centralInductionObj k V).2.β T.obj).hom
  simp only [natTransSimpleEquiv, Equiv.coe_fn_mk]
  rw [leftEndEquiv_app, leftEndEquiv_app]
  change (g ▷ T.obj ≫ c) ▷ U ≫ (α_ _ _ _).hom ≫ T.obj ◁ ev.app U =
    ((X.2.β T).hom ≫ T.obj ◁ g) ▷ U ≫ (α_ _ _ _).hom ≫ T.obj ◁ ev.app U
  calc
    _ = (α_ X.1 T.obj U).hom ≫ (g ▷ (T.obj ⊗ U) ≫ ev.app (T.obj ⊗ U)) ≫ (α_ T.obj U V).hom := by
      rw [comp_whiskerRight, Category.assoc]
      erw [endCrossing_evaluation k V T.obj U]
      monoidal
    _ = (X.2.β T).hom ▷ U ≫ (α_ T.obj X.1 U).hom ≫ T.obj ◁ (g ▷ U ≫ ev.app U) := by
      rw [relativeLift_evaluation, relativeLift_evaluation]
      by_cases hj : S.mem j
      · let J : S.Category := ⟨U,(S.simple_rep _).mpr hj⟩
        erw [relativeFamily_supported X f (T ⊗ J), relativeFamily_supported X f J]
        have h := X.2.monoidal T J
        change X.1 ◁ 𝟙 _ ≫ _ = _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ 𝟙 _ ▷ X.1 at h
        simp only [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id] at h
        rw [h]
        monoidal
      · have p0 : (simpleSupportProjector k S.mem).app (T.obj ⊗ U) = 0 := by
          rw [S.supportProjector_tensor_left T.property, simpleSupportProjector_rep, ite_eq_right hj,
            MonoidalPreadditive.whiskerLeft_zero]
        have z := (relativeFamily_projector X f (T.obj ⊗ U)).symm
        rw [p0, MonoidalPreadditive.zero_whiskerRight, comp_zero] at z
        rw [z, relativeFamily_rep, dite_eq_right hj, MonoidalPreadditive.whiskerLeft_zero, comp_zero, zero_comp, comp_zero, comp_zero]
    _ = _ := by monoidal

/-- The map to the partial end determined by the relative crossing. -/
def relativeInductionLift : X ⟶ relativeInductionObj k S V :=
  (⟨relativeLift X f, relativeLift_comm X f⟩ :
    X ⟶ (RelativeCenter.restrict S.property.ι).obj (centralInductionObj k V)) ≫
      (relativeInductionRetract k S V).r

theorem relativeInductionRetract_proj_incl :
    (relativeInductionRetract k S V).r ≫ (relativeInductionRetract k S V).i =
      relativeInductionProjector k S V := by
  apply RelativeCenter.Hom.ext
  exact (biproduct.toSubtype_fromSubtype _ S.mem).trans (inductionIndexMap_eq_diagonal k V S.mem).symm

theorem relativeInductionLift_incl :
    (relativeInductionLift X f ≫ (relativeInductionRetract k S V).i).f = relativeLift X f := by
  rw [relativeInductionLift, Category.assoc, relativeInductionRetract_proj_incl]
  exact relativeLift_projector X f

theorem relativeInductionLift_injective : Function.Injective (relativeInductionLift X (V := V)) := by
  intro f g e
  have h := congrArg (fun a => (a ≫ (relativeInductionRetract k S V).i).f) e
  simp only [relativeInductionLift_incl] at h
  let I := 𝟙_ S.Category
  have t := congrArg (fun a => a ▷ I.obj ≫ (endEvaluation k V).app I.obj) h
  rw [relativeLift_evaluation, relativeLift_evaluation, relativeFamily_supported X f I,
    relativeFamily_supported X g I] at t
  have u : (𝟙_ C) ◁ f = (𝟙_ C) ◁ g := (cancel_epi (X.2.β I).hom).mp t
  apply (cancel_epi (λ_ X.1).hom).mp
  rw [← leftUnitor_naturality, ← leftUnitor_naturality, u]

/-- Transpose back by including in absolute induction and evaluating at the unit. -/
def relativeInductionDesc (g : X ⟶ relativeInductionObj k S V) : X.1 ⟶ V :=
  (g ≫ (relativeInductionRetract k S V).i).f ≫ endCounit k V

theorem relativeInductionLift_desc (g : X ⟶ relativeInductionObj k S V) :
    relativeInductionLift X (relativeInductionDesc X g) = g := by
  let R := relativeInductionRetract k S V
  let t := g ≫ R.i
  suffices eq : relativeLift X (relativeInductionDesc X g) = t.f by
    have h : relativeInductionLift X (relativeInductionDesc X g) ≫ R.i = t :=
      RelativeCenter.Hom.ext ((relativeInductionLift_incl ..).trans eq)
    have := congrArg (· ≫ R.r) h
    simpa only [t, Category.assoc, R.retract, Category.comp_id] using this
  apply (inductionEndEquiv k _ V).injective
  apply (natTransSimpleEquiv k _ _).injective
  funext j
  change (inductionEndEquiv k _ _ _).app j.rep = (inductionEndEquiv k _ _ _).app j.rep
  rw [inductionEndEquiv_app, inductionEndEquiv_app, relativeLift_evaluation, relativeFamily_rep]
  by_cases hj : S.mem j
  · rw [dite_eq_left hj]
    let J : S.Category := ⟨j.rep,(S.simple_rep j).mpr hj⟩
    change (X.2.β J).hom ≫ j.rep ◁ (t.f ≫ endCounit k V) = _
    rw [whiskerLeft_comp, ← Category.assoc]
    have comm := t.comm J
    change t.f ▷ j.rep ≫ ((centralInductionObj k V).2.β j.rep).hom = (X.2.β J).hom ≫ j.rep ◁ t.f at comm
    rw [← comm, Category.assoc]
    erw [crossing_endCounit k (centralInductionObj k V).2 (endCrossing_evaluation k V) j.rep]
  · rw [dite_eq_right hj]
    have fixed : t ≫ relativeInductionProjector k S V = t := by
      rw [← relativeInductionRetract_proj_incl, show t = g ≫ R.i from rfl]
      change (g ≫ R.i) ≫ R.r ≫ R.i = g ≫ R.i
      rw [Category.assoc, ← Category.assoc R.i, R.retract, Category.id_comp]
    have e := congrArg (fun b => b ▷ j.rep ≫ (endEvaluation k V).app j.rep) (congrArg RelativeCenter.Hom.f fixed)
    change (t.f ≫ inductionIndexMap k V _) ▷ _ ≫ _ = _ at e
    rw [comp_whiskerRight, Category.assoc, inductionIndexMap_evaluation, simpleSupportProjector_rep,
      ite_eq_right hj, MonoidalPreadditive.zero_whiskerRight, comp_zero, comp_zero] at e
    exact e

/-- Relative induction represents maps out of the result of forgetting the relative crossing. -/
def relativeInductionHomEquiv : (X.1 ⟶ V) ≃ (X ⟶ relativeInductionObj k S V) where
  toFun := relativeInductionLift X
  invFun := relativeInductionDesc X
  right_inv := relativeInductionLift_desc X
  left_inv f := relativeInductionLift_injective X (relativeInductionLift_desc X (relativeInductionLift X f))

/-- Relative central induction is right adjoint to the forgetful functor. -/
def relativeInductionAdjunction (S : ClosedSimpleClasses k C) :
    Σ J : C ⥤ RelativeCenter S.property.ι, RelativeCenter.forget S.property.ι ⊣ J := by
  let e (X : RelativeCenter S.property.ι) (V : C) := relativeInductionHomEquiv X (V := V)
  have h (A B : RelativeCenter S.property.ι) (V : C) (u : A ⟶ B) (f : B.1 ⟶ V) :
      e A V (u.f ≫ f) = u ≫ e B V f := by
    apply (e A V).symm.injective
    rw [Equiv.symm_apply_apply]
    change u.f ≫ f = ((u.f ≫ (e B V f).f) ≫ (relativeInductionRetract k S V).i.f) ≫ endCounit k V
    have hb : ((e B V f).f ≫ (relativeInductionRetract k S V).i.f) ≫ endCounit k V = f :=
      (e B V).symm_apply_apply f
    rw [Category.assoc u.f, Category.assoc u.f, hb]
  exact ⟨Adjunction.rightAdjointOfEquiv (F := RelativeCenter.forget S.property.ι) e h,
    Adjunction.adjunctionOfEquivRight (F := RelativeCenter.forget S.property.ι) e h⟩

end CatLib.FusionCenter
