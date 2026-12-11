module

public import CatLib.FusionCategory.Grading.PicardTriple
public import CatLib.FusionCategory.Grading.RealizeComparisons
public import CatLib.FusionCategory.Morita.TripleTransport

/-!
# Associativity on representatives and iterated central translations

The products on `M_g ⊠ M_h ⊠ M_l` give two comparisons of the same
central translations. Their equality is equivalent to associativity
of the realized multiplication maps on the braided center.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory BraidedAutEquivClass
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] (P : PicardMultiplication k G C)

namespace CentralTranslationComparison

omit [IsAlgClosed k] [CharZero k] in
/-- Two comparisons of the same translations agree precisely when
they give the same map into a fixed third comparison. -/
theorem preservedBy_id_iff {E : Type (u+1)} [Category.{u} E] [FusionCategory k E]
    {M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C E}
    (p : M.HasInverse) {F H : Center C ⥤ Center E} [F.Monoidal] [H.Monoidal]
    {a b : CentralTranslationComparison M.carrier (F ⋙ CenterOpposite.functor E)}
    {c : CentralTranslationComparison M.carrier (H ⋙ CenterOpposite.functor E)}
    {v w : F ≅ H} (hv : a.Intertwines c v.hom) (hw : b.Intertwines c w.hom) :
    a.PreservedBy b (BimoduleFunctor.id C E M.carrier) ↔ v = w := by
  constructor
  · intro h
    apply Iso.ext
    apply hv.unique p
    intro Z m
    have e := h Z m
    change 𝟙 _ ≫ (a.iso Z m).hom = (b.iso Z m).hom ≫ 𝟙 _ at e
    rw [Category.id_comp, Category.comp_id] at e
    rw [e]
    exact hw Z m
  · rintro rfl Z m
    change 𝟙 _ ≫ (a.iso Z m).hom = (b.iso Z m).hom ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    let : IsIso (v.hom.app Z).f := inferInstanceAs (IsIso ((Center.forget E).map (v.hom.app Z)))
    exact (cancel_mono (m ⊴ᵣ (v.hom.app Z).f)).mp ((hv Z m).trans (hw Z m).symm)

end CentralTranslationComparison

namespace PicardMultiplication
variable (g h l : G)

local notation "T" g:max => P.centerRepresentatives.F (g⁻¹)
local notation "U" => P.product g h
local notation "V" => P.productTo (mul_assoc g h l)
local notation "W" => P.product h l
local notation "S" => P.product g (h*l)
local notation "A" => P.translationFor g
local notation "B" => P.translationFor h
local notation "D" => P.translationFor l
local notation "I" => P.translationFor (g*(h*l))

/-- First pair the components `M_g` and `M_h`. -/
def leftTranslation :
    CentralTranslationComparison (P.piece (g*(h*l))).carrier
      ((T g ⋙ T h ⋙ T l) ⋙ CenterOpposite.functor C) :=
  letI := (P.hasInverse (g*(h*l))).rightActionDual_isEquivalence
  (U).leftTranslation (V) (A) (B) (D)

/-- First pair the components `M_h` and `M_l`. -/
abbrev rightTranslation :
    CentralTranslationComparison (P.piece (g*(h*l))).carrier
      ((T g ⋙ T h ⋙ T l) ⋙ CenterOpposite.functor C) :=
  (S).comparisonProduct (A) ((W).comparisonProduct (B) (D))

/-- Central translations are independent of the parenthesization. -/
def CoherentTranslations : Prop := ∀ a b c,
  (P.leftTranslation a b c).PreservedBy (P.rightTranslation a b c)
    (BimoduleFunctor.id C C (P.piece (a*(b*c))).carrier)

variable (t : P.centerRepresentatives.Comparisons)

/-- The comparison for `M_g ⊠ M_h → M_j`. The degree order reverses
because the central label travels from left to right. -/
def productMap {a b j : G} (r : a*b = j) : T a ⋙ T b ≅ T j :=
  t.atProduct b⁻¹ a⁻¹ j⁻¹ (by rw [← r, mul_inv_rev])

/-- The label change across `(m ⊠ n) ⊠ p`. -/
def leftMap : T g ⋙ T h ⋙ T l ≅ T (g*(h*l)) :=
  (Functor.associator (T g) (T h) (T l)).symm ≪≫
    Functor.isoWhiskerRight (P.productMap t (a := g) (b := h) rfl) (T l) ≪≫
      P.productMap t (mul_assoc g h l)

/-- The label change across `m ⊠ (n ⊠ p)`. -/
def rightMap : T g ⋙ T h ⋙ T l ≅ T (g*(h*l)) :=
  Functor.isoWhiskerLeft (T g) (P.productMap t (a := h) (b := l) rfl) ≪≫
    P.productMap t (a := g) (b := h*l) rfl

variable {P t}

/-- A comparison realized by the original products computes any reindexed product. -/
theorem RealizesComparisons.productTo (w : P.RealizesComparisons t) {a b j : G} (r : a*b = j) :
    (P.productTo r).Realizes (P.translationFor a) (P.translationFor b)
      (P.translationFor j) (P.productMap t r) := by
  subst j
  exact w a b

/-- The first label change intertwines translations on the left-associated product. -/
theorem RealizesComparisons.left (w : P.RealizesComparisons t) :
    (P.leftTranslation g h l).Intertwines (I) (P.leftMap g h l t).hom := by
  let := (P.hasInverse (g*(h*l))).rightActionDual_isEquivalence
  have f := ((V).comparisonProduct_intertwines (w g h).intertwines
    (CentralTranslationComparison.intertwines_id (D))).comp
      (w.productTo (mul_assoc g h l)).intertwines
  intro Z x
  unfold leftTranslation
  rw [BimoduleTensorProduct.leftTranslation_app]
  have eq := f Z x
  change _ ≫ x ⊴ᵣ (((T l).map ((P.productMap t (a := g) (b := h) rfl).hom.app Z) ≫ 𝟙 _) ≫
      (P.productMap t (mul_assoc g h l)).hom.app Z).f = _ at eq
  change _ ≫ x ⊴ᵣ (𝟙 _ ≫ (T l).map ((P.productMap t (a := g) (b := h) rfl).hom.app Z) ≫
      (P.productMap t (mul_assoc g h l)).hom.app Z).f = _
  rw [Category.id_comp]
  rw [Category.comp_id] at eq
  exact eq

/-- The second label change intertwines translations on the right-associated product. -/
theorem RealizesComparisons.right (w : P.RealizesComparisons t) :
    (P.rightTranslation g h l).Intertwines (I) (P.rightMap g h l t).hom := by
  have f := ((S).comparisonProduct_intertwines
    (CentralTranslationComparison.intertwines_id (A)) (w h l).intertwines).comp
      (w g (h*l)).intertwines
  intro Z x
  have eq := f Z x
  change _ ≫ x ⊴ᵣ ((((T h ⋙ T l).map (𝟙 ((T g).obj Z))) ≫
      (P.productMap t (a := h) (b := l) rfl).hom.app ((T g).obj Z)) ≫
        (P.productMap t (a := g) (b := h*l) rfl).hom.app Z).f = _ at eq
  rw [(T h ⋙ T l).map_id, Category.id_comp] at eq
  exact eq

/-- The two label changes differ by the usual associativity defect. -/
theorem rightMap_defect (Z : Center C) :
    (P.rightMap g h l t).hom.app Z = (P.leftMap g h l t).hom.app Z ≫
      (t.defect l⁻¹ h⁻¹ g⁻¹).app ((T (g*(h*l))).obj Z) := by
  change t.cmp l⁻¹ h⁻¹ (h*l)⁻¹ (mul_inv_rev h l).symm ((T g).obj Z) ≫
      t.cmp (h*l)⁻¹ g⁻¹ _ (mul_inv_rev g (h*l)).symm Z =
        (𝟙 _ ≫ (T l).map ((P.productMap t (a := g) (b := h) rfl).hom.app Z) ≫
          (P.productMap t (mul_assoc g h l)).hom.app Z) ≫ _
  rw [Category.id_comp, Category.assoc]
  exact t.defect_eq l⁻¹ h⁻¹ g⁻¹ (mul_inv_rev h l).symm (mul_inv_rev g h).symm
    (mul_inv_rev g (h*l)).symm (by rw [← mul_inv_rev, mul_assoc]) Z

/-- Associativity on the center is precisely equality of all iterated label changes. -/
theorem associative_iff_map_eq :
    t.Associative ↔ ∀ g h l, P.leftMap g h l t = P.rightMap g h l t := by
  rw [t.associative_iff]
  constructor
  · intro d g h l
    apply Iso.ext
    apply NatTrans.ext
    funext Z
    rw [rightMap_defect, d, TensorIdentityAut.one_app, Category.comp_id]
  · intro h a b c
    obtain ⟨l,rfl⟩ := inv_surjective a
    obtain ⟨j,rfl⟩ := inv_surjective b
    obtain ⟨g,rfl⟩ := inv_surjective c
    apply TensorIdentityAut.ext_of_equivalence (P.centerRepresentatives.T (g*(j*l))⁻¹).equiv
    intro Z
    apply (cancel_epi ((P.leftMap g j l t).hom.app Z)).mp
    rw [TensorIdentityAut.one_app, Category.comp_id]
    exact (rightMap_defect (P := P) (t := t) g j l Z).symm.trans
      (congrArg (fun i => i.hom.app Z) (h g j l).symm)

/-- On realizing products, associativity can be checked on the two
central translations without computing the cohomology class. -/
theorem RealizesComparisons.associative_iff (w : P.RealizesComparisons t) :
    t.Associative ↔ P.CoherentTranslations := by
  rw [associative_iff_map_eq]
  exact forall_congr' fun g => forall_congr' fun h => forall_congr' fun l =>
    (CentralTranslationComparison.preservedBy_id_iff (P.hasInverse _)
      (w.left g h l) (w.right g h l)).symm

end PicardMultiplication
end CatLib
