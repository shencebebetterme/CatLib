/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:25:41 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CrossedLiftEquivalence
public import CatLib.FusionCategory.BraidedAutLift
public import CatLib.CategoryTheory.Monoidal.ReflectTransformation

/-! # Dependence of a crossed lift on its action

For a fully faithful marking, every two lift comparisons are related
by a unique monoidal isomorphism of the prescribed actions. The descent
of the isomorphisms uses fullness after postcomposition with the marking.
-/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding.LiftComparison
open CategoryTheory MonoidalCategory CategoricalGroupAction BraidedAut
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
variable {k G C D : Type*} [Field k] [Group G] [Category* C] [BraidedFusionCategory k C]
    [Category* D] [FusionCategory k D] [CategoricalGroupAction G D] [TensorGroupAction k G D]
    {F : C ⥤ D} [F.Monoidal] {L R : Discrete G ⥤ BraidedAut k C} [L.Monoidal] [R.Monoidal]
    (x : LiftComparison F L)
local notation "T" a:max => act D a
local notation "A" K:max a:max => Functor.obj (BraidedAut.action K) (Discrete.mk a)
local notation "M" K:max a:max b:max => actionMul K (Discrete.mk a) (Discrete.mk b)
local notation "U" => BraidedAut.forget k C
local notation "p" i:max g:max => CategoryTheory.Functor.map (BraidedAut.forget k C) (NatTrans.app (Iso.hom i) (Discrete.mk g))

/-- Change the identification of the action by a monoidal isomorphism. -/
def change (i : L ≅ R) (hi : i.hom.IsMonoidal) : LiftComparison F R where
  iso g := x.iso g ≪≫ Functor.isoWhiskerRight ((U).mapIso (i.app (Discrete.mk g))) F
  monoidal g := by
    let := x.monoidal g
    exact inferInstanceAs ((x.iso g).hom ≫ Functor.whiskerRight (p i g) F).IsMonoidal
  product g h X := by
    have h₀ := hi.tensor (Discrete.mk g) (Discrete.mk h)
    rw [MonoidalCategory.tensorHom_def',Category.assoc] at h₀
    have u : (M L g h).hom.app X ≫ (p i (g*h)).app X =
        (A L g).map ((p i h).app X) ≫ (p i g).app ((A R h).obj X) ≫ (M R g h).hom.app X :=
      NatTrans.congr_app (congrArg (U).map h₀) X
    change (mulIso D g h).hom.app (F.obj X) ≫ (x.iso (g*h)).hom.app X ≫ F.map ((p i (g*h)).app X) =
      (T g).map ((x.iso h).hom.app X ≫ F.map ((p i h).app X)) ≫
        ((x.iso g).hom.app ((A R h).obj X) ≫ F.map ((p i g).app ((A R h).obj X))) ≫ F.map ((M R g h).hom.app X)
    rw [← Category.assoc,x.product,Category.assoc,Category.assoc,← F.map_comp,u,
      F.map_comp,F.map_comp,(T g).map_comp,Category.assoc,Category.assoc]
    erw [← (x.iso g).hom.naturality_assoc ((p i h).app X)]
    rfl

variable [F.Full] [F.Faithful] (y : LiftComparison F R)

/-- Descend each comparison through the full embedding. -/
theorem descend (g : G) :
    ∃ e : (A L g) ≅ (A R g), e.hom.IsMonoidal ∧
      ∀ X, (x.iso g).hom.app X ≫ F.map (e.hom.app X) = (y.iso g).hom.app X := by
  let := x.monoidal g
  let := y.monoidal g
  let : ((x.iso g).symm ≪≫ y.iso g).hom.IsMonoidal :=
    inferInstanceAs ((x.iso g).inv ≫ (y.iso g).hom).IsMonoidal
  obtain ⟨e,⟨d,q⟩,_⟩ := existsUnique_monoidalIso_of_whiskerRight F ((x.iso g).symm ≪≫ y.iso g)
  refine ⟨e,d,fun X => ?_⟩
  have r : F.map (e.hom.app X) = (x.iso g).inv.app X ≫ (y.iso g).hom.app X := NatTrans.congr_app q X
  rw [r,Iso.hom_inv_id_app_assoc]

theorem exists_change : ∃ i : L ≅ R, ∃ hi : i.hom.IsMonoidal, x.change i hi = y := by
  choose e m w using x.descend y
  let i : L ≅ R := Discrete.natIso fun g => isoOfMonoidal (e g.as)
  have a : i.hom.IsMonoidal := by
    apply isMonoidal_of_tensor
    rintro ⟨g⟩ ⟨h⟩
    rw [MonoidalCategory.tensorHom_def',Category.assoc]
    apply (U).map_injective
    ext X
    change (M L g h).hom.app X ≫ (e (g*h)).hom.app X =
      (A L g).map ((e h).hom.app X) ≫ (e g).hom.app ((A R h).obj X) ≫ (M R g h).hom.app X
    apply F.map_injective
    apply (cancel_epi ((T g).map ((x.iso h).hom.app X) ≫ (x.iso g).hom.app ((A L h).obj X))).mp
    simp only [F.map_comp,Category.assoc]
    erw [← reassoc_of% x.product g h X,w (g*h) X,y.product,← w h X,(T g).map_comp,Category.assoc,
      ← (x.iso g).hom.naturality_assoc ((e h).hom.app X),reassoc_of% w g]
    rfl
  refine ⟨i,a,LiftComparison.ext fun g => Iso.ext (NatTrans.ext (funext fun X => ?_))⟩
  exact w g X

/-- The set of action comparisons is identified, with a base comparison,
with the monoidal isomorphisms between the two actions. -/
def changeEquiv : {i : L ≅ R // i.hom.IsMonoidal} ≃ LiftComparison F R :=
  Equiv.ofBijective (fun i => x.change i.val i.property) (by
    constructor
    · rintro ⟨i,hi⟩ ⟨j,hj⟩ q
      apply Subtype.ext
      apply Iso.ext
      apply NatTrans.ext
      funext g
      apply (U).map_injective
      apply NatTrans.ext
      funext X
      apply F.map_injective
      apply (cancel_epi ((x.iso g.as).hom.app X)).mp
      exact congrArg (fun w => (w.iso g.as).hom.app X) q
    · intro y
      obtain ⟨i,h,e⟩ := x.exists_change y
      exact ⟨⟨i,h⟩,e⟩)

end CatLib.CrossedBraiding.LiftComparison
