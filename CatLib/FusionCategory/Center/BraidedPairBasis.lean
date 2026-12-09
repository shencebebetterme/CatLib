module

public import CatLib.Modular.MugerNondegeneracy
public import CatLib.TensorCategory.Ribbon.SMatrix

public import CatLib.FusionCategory.Center.RibbonGenerators
public import CatLib.Modular.CategoricalDimensionQuotient
public import CatLib.FusionCategory.Center.AdjunctionMultiplicities
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-! # The two braided embeddings of a modular category in its center -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory BraidedCategory
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {A : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A]

/-- The center section associated to the reversed braiding. -/
abbrev reverseBraided : A ⥤ Center A := @Center.ofBraided A _ _ (reverseBraiding A)

/-- An object appearing in both braided sections centralizes the entire category. -/
theorem transparent_of_braidedLift_iso {X Y : A}
    (e : Center.ofBraidedObj X ≅ (reverseBraided (A:=A)).obj Y) (Z : A) :
    (doubleBraiding X Z).hom = 𝟙 _ := by
  let f := (Center.forget A).mapIso e
  have eq := e.hom.comm Z
  change f.hom ▷ Z ≫ (β_ Z Y).inv = (β_ X Z).hom ≫ Z ◁ f.hom at eq
  have natural := braiding_naturality_right Z f.hom
  change Z ◁ f.hom ≫ (β_ Z Y).hom = (β_ Z X).hom ≫ f.hom ▷ Z at natural
  apply (cancel_mono (f.hom ▷ Z)).mp
  change ((β_ X Z).hom ≫ (β_ Z X).hom) ≫ f.hom ▷ Z = 𝟙 _ ≫ f.hom ▷ Z
  rw [Category.assoc,←natural,←Category.assoc,←eq,Category.assoc,Iso.inv_hom_id,
    Category.comp_id,Category.id_comp]

variable [RigidCategory A] [Abelian A] [Linear ℂ A] [MonoidalPreadditive A]
  [IsFusionCategory ℂ A] [Fintype (SimpleClass A)] (r : RibbonStructure A)

/-- In a ribbon fusion category with separating Hopf characters the unit is
the only transparent simple object. -/
theorem transparent_simple_eq_unit (separate : Function.Injective (hopfLinkCharacter r))
    (i : SimpleClass A) (tr : ∀ j : SimpleClass A, (doubleBraiding i.rep j.rep).hom = 𝟙 _) :
    i = fusionUnitClass ℂ := by
  let := FusionCategory.ofExisting ℂ A
  let P := r.toBraidingTwist.toPivotal
  let d := fun X : A => ribbonTrace ℂ r X (𝟙 _)
  have dim (X : A) : d X = pivotalDimension ℂ P X :=
    ribbonTrace_id_eq_pivotalDimension ℂ r X
  let u := fusionUnitClass (C:=A) ℂ
  have unit : d u.rep = 1 := by
    exact (dim _).trans ((congrArg _ (pivotalDimension_iso P (fusionUnitClassRepIso ℂ))).trans
      (pivotalDimension_unit P))
  have coeff (j : SimpleClass A) : r.sMatrix ℂ i j = d i.rep*d j.rep := by
    rw [dim, dim]
    exact r.sMatrix_of_centralizes ℂ i j (tr j)
  apply separate
  apply DFunLike.ext
  intro x
  let B := simpleBasis (C:=A) ℂ
  rw [←B.sum_repr x]
  simp only [map_sum,map_zsmul]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (_ • ·)
  rw [show B j = GrothendieckRing.of j.rep from simpleBasis_apply ..,
    hopfLinkCharacter_simple,hopfLinkCharacter_simple,coeff,ModularDimension.sMatrix_vacuum]
  change _ / d i.rep = _ / d u.rep
  rw [unit,div_one,mul_div_cancel_left₀ _ (ribbonDimension_ne_zero r i)]

/-- The two center sections of a modular category have only the vacuum simple
in common. -/
theorem braidedLift_intersection (separate : Function.Injective (hopfLinkCharacter r))
    (i j : SimpleClass A) (e : Center.ofBraidedObj i.rep ≅ (reverseBraided (A:=A)).obj j.rep) :
    i = fusionUnitClass ℂ ∧ j = fusionUnitClass ℂ := by
  have ii := transparent_simple_eq_unit r separate i (fun k => transparent_of_braidedLift_iso e k.rep)
  have ee : i.rep ≅ j.rep := (Center.forget A).mapIso e
  have eq : i=j := i.of_rep.symm.trans ((SimpleClass.of_eq_iff.mpr ⟨ee⟩).trans j.of_rep)
  exact ⟨ii,eq ▸ ii⟩

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Separating Hopf-link characters imply that the entire Müger center consists of sums of units. -/
theorem isMugerNondegenerate_of_separating (separate : Function.Injective (hopfLinkCharacter r)) :
    IsMugerNondegenerate A := by
  let := FusionCategory.ofExisting ℂ A
  let := BraidedFusionCategory.ofExisting ℂ A
  exact (isMugerNondegenerate_iff ℂ).mpr (transparent_simple_eq_unit r separate)

namespace Nondegenerate

omit [Fintype (SimpleClass A)] in
/-- An isomorphism between the two central sections singles out a transparent simple. -/
theorem braidedLift_intersection (nd : IsMugerNondegenerate A) (i j : SimpleClass A)
    (e : Center.ofBraidedObj i.rep ≅ (reverseBraided (A:=A)).obj j.rep) :
    i = fusionUnitClass ℂ ∧ j = fusionUnitClass ℂ := by
  let := FusionCategory.ofExisting ℂ A
  let := BraidedFusionCategory.ofExisting ℂ A
  have ii := (isMugerNondegenerate_iff ℂ).mp nd i (fun j => transparent_of_braidedLift_iso e j.rep)
  let f : i.rep ≅ j.rep := (Center.forget A).mapIso e
  have eq : i = j := i.of_rep.symm.trans ((SimpleClass.of_eq_iff.mpr ⟨f⟩).trans j.of_rep)
  exact ⟨ii, eq ▸ ii⟩

variable [IsFusionCategory ℂ (Center A)]

private instance sectionAdditive : (Center.ofBraided A).Additive where
  map_add := by intros; ext; rfl

omit [Linear ℂ A] [IsFusionCategory ℂ A] [Fintype (SimpleClass A)] [IsFusionCategory ℂ (Center A)] in
private theorem sectionSimple (X : A) [Simple X] : Simple ((Center.ofBraided A).obj X) := by
  let : Simple ((Center.forget A).obj ((Center.ofBraided A).obj X)) := inferInstanceAs (Simple X)
  exact (Center.forget A).simple_of_simple_obj _

/-- The dimension of a Hom space across the two braided embeddings counts
only the unit components. -/
theorem braidedSections_hom_finrank (nd : IsMugerNondegenerate A) (X Y : A) :
    Module.finrank ℂ ((Center.ofBraided A).obj X ⟶ reverseBraided.obj Y) =
      Module.finrank ℂ ((fusionUnitClass ℂ).rep ⟶ X) * Module.finrank ℂ ((fusionUnitClass ℂ).rep ⟶ Y) := by
  let F := Center.ofBraided A
  let G := reverseBraided (A:=A)
  let : G.Additive := by
    let := reverseBraiding A
    exact sectionAdditive
  let u := fusionUnitClass (C:=A) ℂ
  let posSimple (i : SimpleClass A) : Simple (F.obj i.rep) := sectionSimple _
  let negSimple (i : SimpleClass A) : Simple (G.obj i.rep) := by
    let := reverseBraiding A
    exact sectionSimple i.rep
  have unitIso : F.obj u.rep ≅ G.obj u.rep :=
    F.mapIso (fusionUnitClassRepIso ℂ) ≪≫ (Functor.Monoidal.εIso F).symm ≪≫
      Functor.Monoidal.εIso G ≪≫ (G.mapIso (fusionUnitClassRepIso ℂ)).symm
  have cross (i j : SimpleClass A) : Module.finrank ℂ (F.obj i.rep ⟶ G.obj j.rep) =
      if i=u ∧ j=u then 1 else 0 := by
    rw [finrank_hom_simple_simple]
    congr 1
    apply propext
    constructor
    · rintro ⟨f⟩
      exact braidedLift_intersection nd i j f
    · rintro ⟨rfl,rfl⟩
      exact ⟨unitIso⟩
  have one (j : SimpleClass A) : Module.finrank ℂ (F.obj X ⟶ G.obj j.rep) =
      if j=u then Module.finrank ℂ (u.rep ⟶ X) else 0 := by
    rw [←simple_hom_finrank_swap ℂ (G.obj j.rep),hom_finrank_image ℂ F]
    simp_rw [simple_hom_finrank_swap ℂ (G.obj j.rep),cross]
    by_cases e : j=u <;> simp [e]
  change Module.finrank ℂ (F.obj X ⟶ G.obj Y)=_
  rw [hom_finrank_image ℂ G]
  simp_rw [one]
  simp [u,Nat.mul_comm]

@[instance_reducible] private def sectionPairing (X Y : A) [ExactPairing X Y] :
    ExactPairing ((Center.ofBraided A).obj X) ((Center.ofBraided A).obj Y) := by
  let : ExactPairing ((Center.forget A).obj ((Center.ofBraided A).obj X))
      ((Center.forget A).obj ((Center.ofBraided A).obj Y)) := inferInstanceAs (ExactPairing X Y)
  apply ExactPairing.ofFaithful (Center.forget A)
    (Functor.LaxMonoidal.μ (Center.ofBraided A) Y X ≫ (Center.ofBraided A).map (ε_ X Y) ≫ Functor.OplaxMonoidal.η (Center.ofBraided A))
    (Functor.LaxMonoidal.ε (Center.ofBraided A) ≫ (Center.ofBraided A).map (η_ X Y) ≫ Functor.OplaxMonoidal.δ (Center.ofBraided A) X Y)
  · change (𝟙 _ ≫ ε_ X Y ≫ 𝟙 _) = 𝟙 _ ≫ ε_ X Y ≫ 𝟙 _
    rfl
  · change (𝟙 _ ≫ η_ X Y ≫ 𝟙 _) = 𝟙 _ ≫ η_ X Y ≫ 𝟙 _
    rfl

/-- Adjunction moves the positive factors to the source and the reverse factors
to the target. The resulting Hom dimension factors for arbitrary objects. -/
theorem braidedPairObjects_hom_finrank (nd : IsMugerNondegenerate A)
    (i j k l : A) :
    Module.finrank ℂ ((Center.ofBraided A).obj i ⊗ reverseBraided.obj j ⟶
      (Center.ofBraided A).obj k ⊗ reverseBraided.obj l) =
      Module.finrank ℂ (k ⟶ i) * Module.finrank ℂ (j ⟶ l) := by
  let F := Center.ofBraided A
  let G := reverseBraided (A:=A)
  let := sectionPairing k (kᘁ : A)
  let : ExactPairing (G.obj j) (G.obj (jᘁ : A)) := by
    let := reverseBraiding A
    exact sectionPairing _ _
  have move := (tensorRightHomLinearEquiv ℂ (F.obj i) (G.obj j)
    (G.obj (jᘁ : A)) (F.obj k ⊗ G.obj l)).trans
    ((Linear.homCongr ℂ (Iso.refl _) (α_ (F.obj k) (G.obj l) (G.obj (jᘁ : A)))).trans
    ((tensorLeftHomLinearEquiv ℂ (F.obj i) (F.obj k) (F.obj (kᘁ : A))
      (G.obj l ⊗ G.obj (jᘁ : A))).symm.trans (Linear.homCongr ℂ
      (Functor.Monoidal.μIso F (kᘁ : A) i) (Functor.Monoidal.μIso G l (jᘁ : A)))))
  have coeff (a b : A) : Module.finrank ℂ ((fusionUnitClass ℂ).rep ⟶ b ⊗ aᘁ) =
      Module.finrank ℂ (a ⟶ b) := by
    let e := Linear.homCongr ℂ (fusionUnitClassRepIso (C:=A) ℂ) (Iso.refl (b ⊗ aᘁ))
    rw [e.finrank_eq,←(tensorRightHomLinearEquiv ℂ (𝟙_ A) a (aᘁ : A) b).finrank_eq,
      (Linear.homCongr ℂ (λ_ a) (Iso.refl b)).finrank_eq]
  rw [move.finrank_eq,braidedSections_hom_finrank nd,
    (Linear.homCongr ℂ (Iso.refl _) (β_ (kᘁ : A) i)).finrank_eq,coeff,coeff]

/-- Hom spaces between paired lifts of simples have the Kronecker pairing
on the full set of pairs. -/
theorem braidedPair_hom_finrank (nd : IsMugerNondegenerate A)
    (i j k l : SimpleClass A) :
    Module.finrank ℂ ((Center.ofBraided A).obj i.rep ⊗ reverseBraided.obj j.rep ⟶
      (Center.ofBraided A).obj k.rep ⊗ reverseBraided.obj l.rep) =
      (if k=i then 1 else 0) * (if j=l then 1 else 0) := by
  rw [braidedPairObjects_hom_finrank nd,simpleClass_hom_finrank,simpleClass_hom_finrank]

/-- The two braided lifts of any pair of simples have simple tensor product. -/
theorem braidedPair_simple (nd : IsMugerNondegenerate A) (i j : SimpleClass A) :
    Simple ((Center.ofBraided A).obj i.rep ⊗ reverseBraided.obj j.rep) := by
  let X := (Center.ofBraided A).obj i.rep ⊗ reverseBraided.obj j.rep
  have e : Module.finrank ℂ (X ⟶ X) = 1 := by simpa using braidedPair_hom_finrank nd i j i j
  have dim : Module.finrank ℂ (End X) = 1 := End.linearEquiv.finrank_eq.trans e
  let : FiniteDimensional ℂ (End X) := End.linearEquiv.symm.finiteDimensional
  let : Nontrivial (End X) := (Module.finrank_pos_iff (R:=ℂ)).mp (by omega)
  apply (IsMultifusionCategory.semisimple (k:=ℂ) X).simple_of_scalar_end ℂ
  exact ⟨(algebraMap ℂ _).injective,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := Algebra.linearMap ℂ (End X)) (by rw [Module.finrank_self,dim])).mp (algebraMap ℂ _).injective⟩

/-- The simple central label of a pair of braided simple lifts. -/
def braidedPairLabel (nd : IsMugerNondegenerate A) :
    SimpleClass A × SimpleClass A → SimpleClass (Center A) := fun ij =>
  @SimpleClass.of _ _ _ _ (braidedPair_simple nd ij.1 ij.2)

theorem braidedPairLabel_injective (nd : IsMugerNondegenerate A) :
    Function.Injective (braidedPairLabel nd) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  let Aij := (Center.ofBraided A).obj i.rep ⊗ reverseBraided.obj j.rep
  let Akl := (Center.ofBraided A).obj k.rep ⊗ reverseBraided.obj l.rep
  let : Simple Aij := braidedPair_simple nd i j
  let : Simple Akl := braidedPair_simple nd k l
  have z : Module.finrank ℂ (Aij ⟶ Akl)=1 := by
    have iso : Nonempty (Aij ≅ Akl) := SimpleClass.of_eq_iff.mp h
    simp [finrank_hom_simple_simple,iso]
  have eq := (braidedPair_hom_finrank nd i j k l).symm.trans z
  split_ifs at eq with a b
  all_goals simp_all

def braidedPairLabelRepIso (nd : IsMugerNondegenerate A)
    (i j : SimpleClass A) : (braidedPairLabel nd (i,j)).rep ≅
      (Center.ofBraided A).obj i.rep ⊗ reverseBraided.obj j.rep :=
  @SimpleClass.repOfIso _ _ _ _ (braidedPair_simple nd i j)

/-- Fusion of paired central labels is componentwise. -/
theorem braidedPairLabel_fusion (nd : IsMugerNondegenerate A)
    (i j k : SimpleClass A × SimpleClass A) :
    fusionMultiplicity ℂ (braidedPairLabel nd i).rep (braidedPairLabel nd j).rep
      (braidedPairLabel nd k).rep =
      fusionMultiplicity ℂ i.1.rep j.1.rep k.1.rep * fusionMultiplicity ℂ i.2.rep j.2.rep k.2.rep := by
  let F := Center.ofBraided A
  let G := reverseBraided (A:=A)
  let e (s : SimpleClass A × SimpleClass A) := braidedPairLabelRepIso nd s.1 s.2
  rw [fusionMultiplicity_congr ℂ (e i) (e j) (e k)]
  let w₁ : (F.obj i.1.rep ⊗ G.obj i.2.rep) ⊗ (F.obj j.1.rep ⊗ G.obj j.2.rep) ≅
      (F.obj i.1.rep ⊗ F.obj j.1.rep) ⊗ (G.obj i.2.rep ⊗ G.obj j.2.rep) :=
    ⟨tensorμ _ _ _ _,tensorδ _ _ _ _,tensorμ_tensorδ ..,tensorδ_tensorμ ..⟩
  let w := w₁ ≪≫ ((Functor.Monoidal.μIso F _ _) ⊗ᵢ (Functor.Monoidal.μIso G _ _))
  unfold fusionMultiplicity
  rw [(Linear.homCongr ℂ (Iso.refl _) w).finrank_eq,braidedPairObjects_hom_finrank nd,
    ←simple_hom_finrank_swap ℂ k.1.rep]

variable [Fintype (SimpleClass (Center A))]

/-- The two braided embeddings enumerate every central simple once. -/
def braidedPairEquiv (p : PivotalStructure A) (hs : p.IsSpherical)
    (nd : IsMugerNondegenerate A) (u : RibbonStructure (Center A))
    (hu : CenterTwistInducedBy p u.toBraidingTwist) :
    SimpleClass A × SimpleClass A ≃ SimpleClass (Center A) := by
  let f := braidedPairLabel nd
  have inj := braidedPairLabel_injective nd
  let d (i : SimpleClass A) := pivotalDimension ℂ p i.rep
  let w (j : SimpleClass (Center A)) := ‖ribbonSimpleDimension u j‖^2
  have cast (j) : (w j : ℂ) = ribbonSimpleDimension u j^2 := by
    simp only [w,←Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,ribbonSimpleDimension_real,←sq]
  have dim (i j : SimpleClass A) : ribbonSimpleDimension u (f (i,j)) = d i*d j := by
    rw [ribbonSimpleDimension,centerDimension_eq_pivotalDimension p u hu]
    let e := (Center.forget A).mapIso (braidedPairLabelRepIso nd i j)
    exact (congrArg _ (pivotalDimension_iso p e)).trans (pivotalDimension_tensor ℂ p i.rep j.rep)
  have all : ∑ ij, w (f ij) = ∑ j, w j := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,cast,Fintype.sum_prod_type,dim,mul_pow]
    rw [show (∑ j, ribbonSimpleDimension u j ^ 2) = _ from center_ribbon_globalDimension_square p u hu (fun i => congrArg (TensorCategory.unitEndEquiv (k:=ℂ) (C:=A)).symm (hs i.rep).symm)]
    change (∑ i, ∑ j, d i^2*d j^2) = (∑ i, d i^2)^2
    rw [pow_two,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
  refine Equiv.ofBijective f ⟨inj,?_⟩
  intro j
  by_contra miss
  let b := Finset.univ.image f
  have outside : j∈bᶜ := by simpa [b] using miss
  have total : ∑ i∈b, w i = ∑ i, w i := by
    rw [show b = Finset.univ.image f from rfl,Finset.sum_image (fun x _ y _ h => inj h)]
    exact all
  have zero : ∑ i∈bᶜ,w i = 0 := by
    have h := Finset.sum_compl_add_sum b w
    rw [total] at h
    linarith only [h]
  have pos : ∀ i, 0 < w i := fun i => sq_pos_of_pos (norm_pos_iff.mpr (ribbonDimension_ne_zero u i))
  exact (Finset.sum_pos (fun i _ => pos i) ⟨j,outside⟩).ne' zero

@[simp] theorem braidedPairEquiv_apply (p : PivotalStructure A) (hs : p.IsSpherical)
    (nd : IsMugerNondegenerate A) (u : RibbonStructure (Center A))
    (hu : CenterTwistInducedBy p u.toBraidingTwist) (ij : SimpleClass A × SimpleClass A) :
    braidedPairEquiv p hs nd u hu ij = braidedPairLabel nd ij := rfl

end Nondegenerate

/-! The Hopf-character versions use the same label map and representatives. -/

variable [IsFusionCategory ℂ (Center A)]

theorem braidedSections_hom_finrank (separate : Function.Injective (hopfLinkCharacter r)) (X Y : A) :
    Module.finrank ℂ ((Center.ofBraided A).obj X ⟶ reverseBraided.obj Y) =
      Module.finrank ℂ ((fusionUnitClass ℂ).rep ⟶ X) * Module.finrank ℂ ((fusionUnitClass ℂ).rep ⟶ Y) :=
  Nondegenerate.braidedSections_hom_finrank (isMugerNondegenerate_of_separating r separate) X Y

theorem braidedPairObjects_hom_finrank (separate : Function.Injective (hopfLinkCharacter r))
    (i j k l : A) :
    Module.finrank ℂ ((Center.ofBraided A).obj i ⊗ reverseBraided.obj j ⟶
      (Center.ofBraided A).obj k ⊗ reverseBraided.obj l) =
      Module.finrank ℂ (k ⟶ i) * Module.finrank ℂ (j ⟶ l) :=
  Nondegenerate.braidedPairObjects_hom_finrank (isMugerNondegenerate_of_separating r separate) i j k l

theorem braidedPair_hom_finrank (separate : Function.Injective (hopfLinkCharacter r))
    (i j k l : SimpleClass A) :
    Module.finrank ℂ ((Center.ofBraided A).obj i.rep ⊗ reverseBraided.obj j.rep ⟶
      (Center.ofBraided A).obj k.rep ⊗ reverseBraided.obj l.rep) =
      (if k=i then 1 else 0) * (if j=l then 1 else 0) :=
  Nondegenerate.braidedPair_hom_finrank (isMugerNondegenerate_of_separating r separate) i j k l

theorem braidedPair_simple (separate : Function.Injective (hopfLinkCharacter r)) (i j : SimpleClass A) :
    Simple ((Center.ofBraided A).obj i.rep ⊗ reverseBraided.obj j.rep) :=
  Nondegenerate.braidedPair_simple (isMugerNondegenerate_of_separating r separate) i j

def braidedPairLabel (separate : Function.Injective (hopfLinkCharacter r)) :
    SimpleClass A × SimpleClass A → SimpleClass (Center A) :=
  Nondegenerate.braidedPairLabel (isMugerNondegenerate_of_separating r separate)

theorem braidedPairLabel_injective (separate : Function.Injective (hopfLinkCharacter r)) :
    Function.Injective (braidedPairLabel r separate) :=
  Nondegenerate.braidedPairLabel_injective (isMugerNondegenerate_of_separating r separate)

def braidedPairLabelRepIso (separate : Function.Injective (hopfLinkCharacter r))
    (i j : SimpleClass A) : (braidedPairLabel r separate (i,j)).rep ≅
      (Center.ofBraided A).obj i.rep ⊗ reverseBraided.obj j.rep :=
  Nondegenerate.braidedPairLabelRepIso (isMugerNondegenerate_of_separating r separate) i j

theorem braidedPairLabel_fusion (separate : Function.Injective (hopfLinkCharacter r))
    (i j k : SimpleClass A × SimpleClass A) :
    fusionMultiplicity ℂ (braidedPairLabel r separate i).rep (braidedPairLabel r separate j).rep
      (braidedPairLabel r separate k).rep =
      fusionMultiplicity ℂ i.1.rep j.1.rep k.1.rep * fusionMultiplicity ℂ i.2.rep j.2.rep k.2.rep :=
  Nondegenerate.braidedPairLabel_fusion (isMugerNondegenerate_of_separating r separate) i j k

variable [Fintype (SimpleClass (Center A))]

def braidedPairEquiv (p : PivotalStructure A) (hs : p.IsSpherical)
    (separate : Function.Injective (hopfLinkCharacter r)) (u : RibbonStructure (Center A))
    (hu : CenterTwistInducedBy p u.toBraidingTwist) :
    SimpleClass A × SimpleClass A ≃ SimpleClass (Center A) :=
  Nondegenerate.braidedPairEquiv p hs (isMugerNondegenerate_of_separating r separate) u hu

@[simp] theorem braidedPairEquiv_apply (p : PivotalStructure A) (hs : p.IsSpherical)
    (separate : Function.Injective (hopfLinkCharacter r)) (u : RibbonStructure (Center A))
    (hu : CenterTwistInducedBy p u.toBraidingTwist) (ij : SimpleClass A × SimpleClass A) :
    braidedPairEquiv r p hs separate u hu ij = braidedPairLabel r separate ij :=
  Nondegenerate.braidedPairEquiv_apply p hs (isMugerNondegenerate_of_separating r separate) u hu ij

end CatLib.FusionCenter
