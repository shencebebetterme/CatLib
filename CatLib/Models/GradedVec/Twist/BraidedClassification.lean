/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:04:29 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.Braiding
public import CatLib.Models.GradedVec.Twist.Classification
public import CatLib.GroupTheory.AbelianTraceKernel
public import CatLib.GroupTheory.AbelianTracePullback
public import CatLib.TensorCategory.BraidedAutoequivalence
import CatLib.FusionCategory.Pointed.Braided.Transport

/-! # Realization and classification of the braided graded models

The actual self-crossing on the degree-a line is multiplication by c(a,a).
Every quadratic form on a finite abelian group therefore has a pointed
braided realization. An isometry lifts to a linear braided equivalence
by regrading and changing the tensorator on homogeneous vectors.
-/

@[expose] public section
noncomputable section
namespace CatLib.AbelianThreeCocycle
open CategoryTheory MonoidalCategory GradedVec TwistedGradedVec
universe u
variable {k G H : Type u} [Field k] [CommGroup G] [CommGroup H]
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive

/-- The finite-dimensional graded spaces of a braided cocycle. -/
abbrev Vec (v : cocycles G kˣ) := TwistedGradedVec v.val.1 (Laws.pentagon v.property)

/-- On the line in degree a the self-crossing is its diagonal scalar. -/
theorem self_line (v : cocycles G kˣ) (a : G) :
    letI := twistedBraiding v.property
    let L : Vec v := line k a
    (β_ L L).hom = (v.val.2 a a : k) • 𝟙 (L ⊗ L) := by
  let := twistedBraiding v.property
  apply ObjectProperty.hom_ext
  apply homogeneousTensor_ext
  intro i j x y
  change (crossing v.val.2 (line k a).obj (line k a).obj).app ⟨i*j⟩
    (pureTensor _ _ rfl x y) = (v.val.2 a a : k) • pureTensor _ _ rfl x y
  rw [crossing_pure]
  by_cases hi : a = i
  · subst i
    by_cases hj : a = j
    · subst j
      obtain ⟨r,rfl⟩ := exists_smul_lineVector a x
      obtain ⟨s,rfl⟩ := exists_smul_lineVector a y
      simp only [pureTensor_smul_left, pureTensor_smul_right, smul_smul, mul_comm r s]
    · simp [@Subsingleton.elim _ (line_off k hj) y 0]
  · simp [@Subsingleton.elim _ (line_off k hi) x 0]

/-- Essential surjectivity on quadratic forms via actual braided pointed
fusion categories, including positive characteristic. -/
theorem exists_braided_realization [Finite G] (q : quadraticForms G kˣ) :
    ∃ v : cocycles G kˣ, letI := twistedBraiding v.property
      ∀ a : G, let L : Vec v := line k a
        (β_ L L).hom = (q.val a : k) • 𝟙 (L ⊗ L) := by
  obtain ⟨v,hv⟩ := exists_cocycle q
  exact ⟨v, fun a => (self_line v a).trans (by rw [hv])⟩

/-- For algebraically closed scalars the grading group need not be
finite. The model still consists of finite dimensional graded spaces. -/
theorem exists_braided_realization_of_isAlgClosed [IsAlgClosed k] (q : quadraticForms G kˣ) :
    ∃ v : cocycles G kˣ, letI := twistedBraiding v.property
      ∀ a : G, let L : Vec v := line k a
        (β_ L L).hom = (q.val a : k) • 𝟙 (L ⊗ L) := by
  obtain ⟨z,hz⟩ := (traceEquivUnits G k).surjective q
  induction z using QuotientGroup.induction_on with
  | H v =>
    subst q
    exact ⟨v, self_line v⟩

theorem gauge_crossing {v w : cocycles G kˣ} {j : G → G → kˣ}
    (h : v = w * boundary G kˣ j) (X Y : Discrete G ⥤ ModuleCat k) :
    pairScale (fun a b => (j a b : k)) X Y ≫ crossing v.val.2 X Y =
      crossing w.val.2 X Y ≫ pairScale (fun a b => (j a b : k)) Y X := by
  apply homogeneousTensor_ext
  intro a b x y
  simp only [NatTrans.comp_app, ModuleCat.comp_apply, crossing_pure, pairScale_pureTensor, map_smul, smul_smul]
  apply congrArg (· • _)
  have hg := congrArg (fun p : cocycles G kˣ => p.val.2 a b) h
  change v.val.2 a b = w.val.2 a b * (j b a / j a b) at hg
  rw [← mul_div_assoc, eq_div_iff_mul_eq', mul_comm (v.val.2 a b)] at hg
  exact congrArg Units.val hg

/-- On the same degree group, an abelian boundary changes the actual
graded tensorator by j and preserves the braiding. -/
def gaugeEquivalence (v w : cocycles G kˣ) (j : G → G → kˣ) (h : v = w * boundary G kˣ j) :
    letI := twistedBraiding v.property
    letI := twistedBraiding w.property
    LinearBraidedEquivalence k (Vec v) (Vec w) := by
  letI := twistedBraiding v.property
  letI := twistedBraiding w.property
  have gauge : IsAssociatorGauge v.val.1 w.val.1 j :=
    fun x y z => congrArg (fun p : cocycles G kˣ => p.val.1 x y z) h
  let E := changeTwist (Laws.pentagon v.property) (Laws.pentagon w.property)
  let m := gaugeMonoidal (Laws.pentagon v.property) (Laws.pentagon w.property) gauge
  refine { equiv := E
           braided := { m with braided := ?_ }
           additive := inferInstanceAs (𝟭 (GradedVec k G)).Additive
           linear := inferInstanceAs ((𝟭 (GradedVec k G)).Linear k) }
  exact fun X Y => ObjectProperty.hom_ext _ (gauge_crossing h X.obj Y.obj)

theorem reindex_crossing (c : H → H → kˣ) (e : G ≃* H) (X Y : Discrete H ⥤ ModuleCat k) :
    reindexTensorHom e X Y ≫ Functor.whiskerLeft (Discrete.equivalence e.toEquiv).functor (crossing c X Y) =
      crossing (fun a b => c (e a) (e b)) (reindexDiagram e.toEquiv X) (reindexDiagram e.toEquiv Y) ≫
        reindexTensorHom e Y X := by
  apply homogeneousTensor_ext
  intro a b x y
  simp only [NatTrans.comp_app, ModuleCat.comp_apply, crossing_pure, reindexTensorHom_pure, map_smul]
  change (crossing c X Y).app _ (pureTensor X Y _ x y) = _
  rw [crossing_pure]
  rfl

/-- Pullback by a degree isomorphism preserves the weighted crossing. -/
def regradeEquivalence (w : cocycles H kˣ) (e : G ≃* H) :
    letI := twistedBraiding w.property
    letI := twistedBraiding (pull e.toMonoidHom w).property
    LinearBraidedEquivalence k (Vec w) (Vec (pull e.toMonoidHom w)) := by
  letI := twistedBraiding w.property
  letI := twistedBraiding (pull e.toMonoidHom w).property
  let E := regrade e (Laws.pentagon w.property)
  let m := regradeMonoidal e (Laws.pentagon w.property)
  refine { equiv := E
           braided := { m with braided := ?_ }
           additive := Functor.additive_of_preserves_binary_products (reindex (k := k) e.toEquiv).functor
           linear := reindexLinear e.toEquiv }
  exact fun X Y => ObjectProperty.hom_ext _ (reindex_crossing w.val.2 e X.obj Y.obj)

/-- An isomorphism of the quadratic groups gives a braided tensor equivalence
of the actual model categories. -/
def equivalenceOfIsometry (v : cocycles G kˣ) (w : cocycles H kˣ)
    (e : G ≃* H) (t : ∀ a, v.val.2 a a = w.val.2 (e a) (e a)) :
    letI := twistedBraiding v.property
    letI := twistedBraiding w.property
    LinearBraidedEquivalence k (Vec v) (Vec w) := by
  let u := pull e.toMonoidHom w
  have hex := (exists_gauge_iff v u).mpr t
  let j := hex.choose
  have hj : v = u * boundary G kˣ j := hex.choose_spec
  letI := twistedBraiding v.property
  letI := twistedBraiding w.property
  letI := twistedBraiding u.property
  exact (gaugeEquivalence v u j hj).trans (regradeEquivalence w e).symm

/-- The chosen equivalence sends each standard line to its specified degree. -/
theorem equivalenceOfIsometry_line (a : cocycles G kˣ) (b : cocycles H kˣ)
    (e : G ≃* H) (t : ∀ x, a.val.2 x x = b.val.2 (e x) (e x)) (x : G) :
    letI := twistedBraiding a.property
    letI := twistedBraiding b.property
    Nonempty ((equivalenceOfIsometry a b e t).equiv.functor.obj (line k x) ≅ line k (e x)) := by
  let R := regrade e (Laws.pentagon b.property)
  exact ⟨R.inverse.mapIso (regradeLine e (Laws.pentagon b.property) x).symm ≪≫ R.unitIso.symm.app (line k (e x))⟩

/-- The self-crossing of the image of a line is determined by the source
cocycle, even if the target is not presented as graded vector spaces. -/
theorem image_self_line (v : cocycles G kˣ) {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] :
    letI := twistedBraiding v.property
    ∀ (F : Vec v ⥤ C) [F.Additive] [F.Linear k] [F.Braided] (a : G),
      (β_ (F.obj (line k a)) (F.obj (line k a))).hom = (v.val.2 a a : k) • 𝟙 (F.obj (line k a) ⊗ F.obj (line k a)) := by
  let := twistedBraiding v.property
  intro F _ _ _ a
  exact CatLib.TensorCategory.map_braiding_self_eq_smul F (self_line v a)

/-- A faithful braided realization detects the diagonal from the
self-crossings in its target. -/
theorem diagonal_of_image (v : cocycles G kˣ) {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] :
    letI := twistedBraiding v.property
    ∀ (F : Vec v ⥤ C) [F.Additive] [F.Linear k] [F.Faithful] [F.Braided] (a : G) (z : kˣ),
      (β_ (F.obj (line k a)) (F.obj (line k a))).hom = (z : k) • 𝟙 (F.obj (line k a) ⊗ F.obj (line k a)) →
      v.val.2 a a = z := by
  let := twistedBraiding v.property
  intro F _ _ _ _ a z h
  let X : Vec v := line k a
  have ne : 𝟙 (F.obj X ⊗ F.obj X) ≠ 0 := by
    intro eq
    have zero := (Limits.IsZero.iff_id_eq_zero _).mpr eq
    have t : 𝟙 (X ⊗ X) = 0 := by
      apply F.map_injective
      rw [F.map_id, F.map_zero]
      exact (zero.of_iso (Functor.Monoidal.μIso F X X).symm).eq_of_src _ _
    exact Simple.not_isZero (line k (a*a))
      (((Limits.IsZero.iff_id_eq_zero _).mpr t).of_iso (tensorLines _ v.property.pentagon a a).symm)
  exact Units.ext (smul_left_injective k ne ((image_self_line v F a).symm.trans h))

/-- A linear braided functor preserves the diagonal scalar on any line
whose image is identified with a target line. -/
theorem diagonal_of_line_iso (v : cocycles G kˣ) (w : cocycles H kˣ) :
    letI := twistedBraiding v.property
    letI := twistedBraiding w.property
    ∀ (F : Vec v ⥤ Vec w) [F.Additive] [F.Linear k] [F.Braided] (a : G) (b : H),
      (F.obj (line k a) ≅ line k b) → v.val.2 a a = w.val.2 b b := by
  let := twistedBraiding v.property
  let := twistedBraiding w.property
  intro F _ _ _ a b i
  let Y : Vec w := line k b
  have source := image_self_line v F a
  have eq := BraidedCategory.braiding_naturality i.hom i.hom
  rw [self_line w b, source, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp] at eq
  have ne : i.hom ⊗ₘ i.hom ≠ 0 := by
    intro h
    have zero := (Limits.IsZero.iff_id_eq_zero (Y ⊗ Y)).mpr (by
      calc
        𝟙 _ = (i.inv ⊗ₘ i.inv) ≫ (i.hom ⊗ₘ i.hom) := (i ⊗ᵢ i).inv_hom_id.symm
        _ = 0 := by rw [h, Limits.comp_zero])
    have lineIso : Y ⊗ Y ≅ (show Vec w from line k (b*b)) := GradedVec.lineTensorIso k _ _
    exact Simple.not_isZero (line k (b*b)) (zero.of_iso lineIso.symm)
  exact Units.ext (smul_left_injective k ne eq.symm)

/-- Conversely a linear braided equivalence preserves the diagonal on every
line, up to the induced group isomorphism. -/
theorem exists_isometry_of_equivalence (v : cocycles G kˣ) (w : cocycles H kˣ) :
    letI := twistedBraiding v.property
    letI := twistedBraiding w.property
    LinearBraidedEquivalence k (Vec v) (Vec w) →
      ∃ e : G ≃* H, ∀ a, v.val.2 a a = w.val.2 (e a) (e a) := by
  let := twistedBraiding v.property
  let := twistedBraiding w.property
  intro E
  let F := E.equiv.functor
  let e := gradingGroupOfEquivalence v.val.1 (Laws.pentagon v.property) (Laws.pentagon w.property) E.equiv
  refine ⟨e, fun a => ?_⟩
  let X : Vec v := line k a
  let Y : Vec w := line k (e a)
  obtain ⟨i : F.obj X ≅ Y⟩ := maps_line_to_gradingGroupOfEquivalence
    (Laws.pentagon v.property) (Laws.pentagon w.property) E.equiv a
  exact diagonal_of_line_iso v w F a (e a) i

/-- Isometry classification of the models by actual linear braided equivalences. -/
theorem braided_equivalent_iff_isometry (v : cocycles G kˣ) (w : cocycles H kˣ) :
    letI := twistedBraiding v.property
    letI := twistedBraiding w.property
    Nonempty (LinearBraidedEquivalence k (Vec v) (Vec w)) ↔
      ∃ e : G ≃* H, ∀ a, v.val.2 a a = w.val.2 (e a) (e a) :=
  ⟨fun ⟨E⟩ => exists_isometry_of_equivalence v w E,
    fun ⟨e, t⟩ => ⟨equivalenceOfIsometry v w e t⟩⟩

/-- The marked classification of the graded models. The prescribed
group isomorphism must identify their actual cohomology classes. -/
theorem exists_equivalence_on_lines_iff (v : cocycles G kˣ) (w : cocycles H kˣ) (e : G ≃* H) :
    letI := twistedBraiding v.property
    letI := twistedBraiding w.property
    (∃ E : LinearBraidedEquivalence k (Vec v) (Vec w),
      ∀ a, Nonempty (E.equiv.functor.obj (line k a) ≅ line k (e a))) ↔
        (QuotientGroup.mk v : Cohomology G kˣ) = pullClass e.toMonoidHom (QuotientGroup.mk w) := by
  let := twistedBraiding v.property
  let := twistedBraiding w.property
  rw [class_eq_pullClass_iff]
  constructor
  · rintro ⟨E,h⟩ a
    exact diagonal_of_line_iso v w E.equiv.functor a (e a) (h a).some
  · intro t
    exact ⟨equivalenceOfIsometry v w e t, equivalenceOfIsometry_line v w e t⟩

/-- Forgetting the markings takes the orbit under regrading. -/
theorem braided_equivalent_iff_pullClass (v : cocycles G kˣ) (w : cocycles H kˣ) :
    letI := twistedBraiding v.property
    letI := twistedBraiding w.property
    Nonempty (LinearBraidedEquivalence k (Vec v) (Vec w)) ↔
      ∃ e : G ≃* H, (QuotientGroup.mk v : Cohomology G kˣ) =
        pullClass e.toMonoidHom (QuotientGroup.mk w) :=
  (braided_equivalent_iff_isometry v w).trans <| exists_congr fun e =>
    (class_eq_pullClass_iff e.toMonoidHom v w).symm

end CatLib.AbelianThreeCocycle
