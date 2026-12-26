/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.ModularExtension.Mext.Equivalence
public import CatLib.FusionCategory.ModularExtension.Relative.CentreLift
public import CatLib.FusionCategory.Witt.LocalDimension

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
open CatLib
/-!
# Local modules as the centralizer in the centre of an equivalent category

Let `A` be a condensable algebra of a non-degenerate braided fusion category `P`, and `F` a fusion
category that is monoidally equivalent to the modules over `A`, the free modules corresponding to
the values of a braided functor `G : P ⥤ Z(F)`. A braided fusion category `W` with a braided functor
to `Z(F)`, for the reverse braiding, that is full and faithful to `F` and whose values centralize
those of `G`, is equivalent to the category of local `A`-modules if the dimensions agree:
`CatLib.LocalModules.isEquivalentExtension_of_centralize`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

universe v v₃ v₄ u₁ u₂ u₃ u₄

namespace CatLib.TensorCategory

open CategoryTheory.Functor (MonoidallyIso)

/-- The underlying functor of the central functor is the free module functor. -/
theorem ProjMod.monoidallyIso_central {P : Type u₁} [Category.{v} P] [MonoidalCategory P]
    [BraidedCategory P] (A : P) [MonObj A] [IsCommMonObj A] :
    MonoidallyIso (ProjMod.central A ⋙ Center.forget (ProjMod A)) (ProjMod.free A) :=
  ⟨Iso.refl _,
    { unit := (Category.comp_id _).trans
        ((Category.id_comp _).trans (ProjMod.forget_map_ε_central (L := A)))
      tensor := fun X Y => (Category.comp_id _).trans (((Category.id_comp _).trans
        (ProjMod.forget_map_μ_central (L := A) X Y)).trans ((congrArg (· ≫ _)
          (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm) }⟩

/-- The functor between the centres of equivalent categories lies over the equivalence. -/
theorem CenterTransport.monoidallyIso_centerFunctor {C : Type u₁} [Category.{v} C]
    [MonoidalCategory C] {D : Type u₂} [Category.{v} D] [MonoidalCategory D] (e : C ≌ D)
    [e.functor.Monoidal] : MonoidallyIso (centerFunctor e ⋙ Center.forget D)
      (Center.forget C ⋙ e.functor) := by
  refine ⟨Iso.refl _, ⟨?_, fun X Y => ?_⟩⟩
  · exact (Category.comp_id _).trans ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
      (congrArg (Functor.LaxMonoidal.ε e.functor ≫ ·) (e.functor.map_id _).symm)))
  · exact (Category.comp_id _).trans ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
      ((congrArg (Functor.LaxMonoidal.μ e.functor X.1 Y.1 ≫ ·) (e.functor.map_id _).symm).trans
        ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (id_tensorHom_id _ _).symm)))))

section RevLift

variable {Z : Type u₁} [Category.{v₄} Z] [MonoidalCategory Z] [BraidedCategory Z]
  {W : Type u₂} [Category.{v} W] [MonoidalCategory W] [BraidedCategory W]
  (S : ObjectProperty Z) [S.IsMonoidal] (w : RevBraided W ⥤ Z) (hw : ∀ Y, S (w.obj Y))

/-- A functor for the reverse braiding with values in a full subcategory, as a functor to the
subcategory with the reverse braiding. -/
def RevBraided.lift : W ⥤ RevBraided S.FullSubcategory :=
  S.lift w hw

instance [w.Monoidal] : (RevBraided.lift S w hw).Monoidal :=
  SubcategoryLift.monoidal S w hw

instance [w.Braided] : (RevBraided.lift S w hw).Braided where
  braided X Y := by
    have hb : Functor.LaxMonoidal.μ w Y X ≫ w.map (@BraidedCategory.braiding W _ _ _ X Y).inv =
        (β_ (w.obj Y) (w.obj X)).hom ≫ Functor.LaxMonoidal.μ w X Y :=
      Functor.LaxBraided.braided (F := w) Y X
    have h : Functor.LaxMonoidal.μ w Y X ≫ w.map (@BraidedCategory.braiding W _ _ _ X Y).inv ≫
        w.map (@BraidedCategory.braiding W _ _ _ X Y).hom = Functor.LaxMonoidal.μ w Y X :=
      (congrArg (_ ≫ ·) ((w.map_comp _ _).symm.trans
        ((congrArg w.map (Iso.inv_hom_id _)).trans (w.map_id _)))).trans (Category.comp_id _)
    exact ObjectProperty.hom_ext S ((Iso.eq_inv_comp (β_ (w.obj Y) (w.obj X))).2
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hb.symm).trans
        ((Category.assoc _ _ _).trans h))))

/-- The inclusion of a full subcategory with the reverse braiding. -/
def RevBraided.ι : RevBraided S.FullSubcategory ⥤ Z :=
  S.ι

instance : (RevBraided.ι S).Monoidal :=
  inferInstanceAs S.ι.Monoidal

instance : (RevBraided.ι S).Faithful :=
  inferInstanceAs S.ι.Faithful

omit [BraidedCategory Z] [BraidedCategory W] in
/-- The lift to a full subcategory with the reverse braiding, followed by the inclusion, is the
given functor. -/
theorem RevBraided.lift_comp_ι [w.Monoidal] {D : Type u₃} [Category.{v₃} D] [MonoidalCategory D]
    (j : D ⥤ W) [j.Monoidal] :
    MonoidallyIso (j ⋙ RevBraided.lift S w hw ⋙ RevBraided.ι S) (RevBraided.toRev j ⋙ w) := by
  refine ⟨Iso.refl _, ⟨?_, fun X Y => ?_⟩⟩
  · exact (Category.comp_id _).trans
      (congrArg (· ≫ w.map (Functor.LaxMonoidal.ε j)) (Category.id_comp _))
  · exact (Category.comp_id _).trans
      ((congrArg (· ≫ w.map (Functor.LaxMonoidal.μ j X Y)) (Category.id_comp _)).trans
        ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (id_tensorHom_id _ _).symm)))

omit [MonoidalCategory Z] [BraidedCategory Z] [MonoidalCategory W] [BraidedCategory W]
  [S.IsMonoidal] in
theorem RevBraided.lift_additive [Preadditive Z] [Preadditive W] [w.Additive] :
    (RevBraided.lift S w hw).Additive :=
  SubcategoryLift.additive S w hw

omit [MonoidalCategory Z] [BraidedCategory Z] [MonoidalCategory W] [BraidedCategory W]
  [S.IsMonoidal] in
theorem RevBraided.lift_linear {k : Type*} [Field k] [Preadditive Z] [Linear k Z] [Preadditive W]
    [Linear k W] [w.Additive] [w.Linear k] : (RevBraided.lift S w hw).Linear k where
  map_smul f r := ObjectProperty.hom_ext S (w.map_smul r f)

end RevLift

end CatLib.TensorCategory

namespace CatLib.LocalModules
open CatLib.TensorCategory
open CategoryTheory.Functor (MonoidallyIso)
set_option backward.isDefEq.respectTransparency false

variable {P : Type u₁} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P] [AdmitsFusion ℂ P]
  [HasCoequalizers P] [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {F : Type u₂} [Category.{v} F] [Preadditive F] [Linear ℂ F] [MonoidalCategory F]
  [MonoidalPreadditive F] [MonoidalLinear ℂ F]
  {W : Type u₃} [Category.{v} W] [Preadditive W] [Linear ℂ W] [MonoidalCategory W]
  [BraidedCategory W] [AdmitsFusion ℂ W]
  {D : Type u₄} [Category.{v₄} D] [MonoidalCategory D] [BraidedCategory D]
  {A : P} [MonObj A] [IsCommMonObj A]

section Forget

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  (B : C) [MonObj B] [IsCommMonObj B]

/-- The underlying module of an object of the centralizer of the central functor. -/
noncomputable def centralizerForget :
    RevBraided (braidedCentralizer (ProjMod.central B).essImage).FullSubcategory ⥤ ProjMod B :=
  RevBraided.ι (braidedCentralizer (ProjMod.central B).essImage) ⋙ Center.forget (ProjMod B)

noncomputable instance : (centralizerForget B).Monoidal :=
  inferInstanceAs (RevBraided.ι (braidedCentralizer (ProjMod.central B).essImage) ⋙
    Center.forget (ProjMod B)).Monoidal

instance : (centralizerForget B).Faithful :=
  inferInstanceAs (RevBraided.ι (braidedCentralizer (ProjMod.central B).essImage) ⋙
    Center.forget (ProjMod B)).Faithful

instance : (centralizerForget B).Full where
  map_surjective {X Y} g := by
    obtain ⟨f, hf⟩ := Center.exists_map_eq_of_centralizer_essImage (ProjMod.central B)
      ProjMod.exists_retract_forget_central X.property Y.property g
    exact ⟨ObjectProperty.homMk f, hf⟩

end Forget

/-- **Local modules as a centralizer.**  Let `A` be a condensable algebra of a non-degenerate
braided fusion category `P`, `K` a monoidal equivalence from the modules over `A` to a fusion
category `F` under which the free modules are the values of a braided functor `G : P ⥤ Z(F)`, and
`w : W ⥤ Z(F)` a functor, braided for the reverse braiding of `W`, that is full and faithful to `F`
and whose values centralize those of `G`. If the dimension of `W` is at least that of the category
of local `A`-modules, then `W` is equivalent to that category. The equivalence is compatible with
braided functors `d : D ⥤ P`, with values centralizing `A`, and `j : D ⥤ W` that agree in `F`. -/
theorem isEquivalentExtension_of_centralize (hP : HasTrivialMugerCenter P)
    (hA : IsCondensable ℂ A) (K : ProjMod A ⥤ F) [K.Monoidal] [K.IsEquivalence] [K.Additive]
    [K.Linear ℂ] (G : P ⥤ Center F) [G.Braided]
    (hK : MonoidallyIso (ProjMod.free A ⋙ K) (G ⋙ Center.forget F))
    (w : RevBraided W ⥤ Center F) [w.Braided] [w.Additive] [w.Linear ℂ]
    [(w ⋙ Center.forget F).Full] [(w ⋙ Center.forget F).Faithful]
    (hw : ∀ X Y, Centralizes (G.obj X) (w.obj Y))
    (hdim : fusionGlobalFPDim (C := P) ℂ ≤ fusionGlobalFPDim (C := W) ℂ * FPdim A ^ 2) (d : D ⥤ P) [d.Braided]
    (hd : ∀ c, Centralizes (d.obj c) A) (j : D ⥤ W) [j.Braided]
    (hj : MonoidallyIso (d ⋙ G ⋙ Center.forget F)
      (RevBraided.toRev j ⋙ w ⋙ Center.forget F)) :
    LinearBraidedEquivalence.Over ℂ (freeOn d _ hd) j := by
  let E : ProjMod A ≌ F := K.asEquivalence
  let _ : E.functor.Monoidal := ‹K.Monoidal›
  let _ : E.inverse.Monoidal := E.inverseMonoidal
  let _ : E.symm.functor.Monoidal := E.inverseMonoidal
  have : E.IsMonoidal := isMonoidal_inverseMonoidal E
  let Z : Center F ⥤ Center (ProjMod A) := CenterTransport.centerFunctor E.symm
  let _ : Z.Braided := CenterTransport.centerFunctorBraided E.symm
  let α : P ⥤ Center (ProjMod A) := ProjMod.central A
  have hZ : MonoidallyIso (Z ⋙ Center.forget (ProjMod A))
      (Center.forget F ⋙ E.inverse) := CenterTransport.monoidallyIso_centerFunctor E.symm
  have h₁ : MonoidallyIso (G ⋙ Z) α := by
    refine Center.monoidallyIso_of_forget ProjMod.exists_retract_forget_central ?_
    refine (MonoidallyIso.assoc _ _ _).trans ((hZ.comp_left G).trans ?_)
    refine (MonoidallyIso.assoc _ _ _).symm.trans ((hK.symm.comp_right E.inverse).trans ?_)
    refine (MonoidallyIso.assoc _ _ _).trans (((MonoidallyIso.unit E).comp_left _).trans ?_)
    exact (MonoidallyIso.comp_id _).trans (ProjMod.monoidallyIso_central A).symm
  obtain ⟨t, -⟩ := h₁
  let S := braidedCentralizer α.essImage
  let w' : RevBraided W ⥤ Center (ProjMod A) := w ⋙ Z
  have hw' (Y : RevBraided W) : S (w'.obj Y) := fun X hX =>
    (Centralizes.of_iso_right hX.getIso
      (Centralizes.of_iso_left (t.app _) (Centralizes.map Z (hw _ Y))).symm)
  have : IsIdempotentComplete P :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite (k := ℂ)
  have hsep : IsSeparableAlgebra A := hA.2.1
  let V := centralizerForget A
  let q := toCentralizer hsep
  let c := RevBraided.lift S w' hw'
  have : (c ⋙ V).Full := inferInstanceAs ((w ⋙ Center.forget F) ⋙ E.inverse).Full
  have : (c ⋙ V).Faithful := inferInstanceAs ((w ⋙ Center.forget F) ⋙ E.inverse).Faithful
  have : c.Full := Functor.Full.of_comp_faithful c V
  have : c.Faithful := Functor.Faithful.of_comp c V
  have hq : MonoidallyIso (q ⋙ V) (toProjMod hsep) := by
    refine ⟨Iso.refl _, ⟨?_, fun X Y => ?_⟩⟩
    · exact (Category.comp_id _).trans ((congrArg (· ≫ _) (Category.id_comp _)).trans
        (Category.id_comp _))
    · exact (Category.comp_id _).trans (((congrArg (· ≫ _) (Category.id_comp _)).trans
        (Category.id_comp _)).trans ((Category.id_comp _).symm.trans
          (congrArg (· ≫ _) (id_tensorHom_id _ _).symm)))
  have hqV : MonoidallyIso (freeOn d _ hd ⋙ q ⋙ V) (d ⋙ ProjMod.free A) :=
    (hq.comp_left _).trans ⟨freeOnToProjModIso d hd hsep,
      isMonoidal_freeOnToProjModIso_hom d hd hsep (ev_μ hsep) (ev_ε hsep)⟩
  let U := Center.forget F
  let U' := Center.forget (ProjMod A)
  let j' := RevBraided.toRev j
  have h₁ : MonoidallyIso (j ⋙ c ⋙ V) ((j ⋙ c ⋙ RevBraided.ι S) ⋙ U') :=
    ((MonoidallyIso.assoc c (RevBraided.ι S) U').symm.comp_left j).trans
      (MonoidallyIso.assoc j (c ⋙ RevBraided.ι S) U').symm
  have h₂ : MonoidallyIso ((j ⋙ c ⋙ RevBraided.ι S) ⋙ U') ((j' ⋙ w ⋙ Z) ⋙ U') :=
    (RevBraided.lift_comp_ι S w' hw' j).comp_right U'
  have h₃ : MonoidallyIso ((j' ⋙ w ⋙ Z) ⋙ U') ((j' ⋙ w ⋙ U) ⋙ E.inverse) :=
    (MonoidallyIso.assoc j' (w ⋙ Z) U').trans ((((MonoidallyIso.assoc w Z U').trans
      ((hZ.comp_left w).trans (MonoidallyIso.assoc w U E.inverse).symm)).comp_left j').trans
        (MonoidallyIso.assoc j' (w ⋙ U) E.inverse).symm)
  have h₄ : MonoidallyIso ((j' ⋙ w ⋙ U) ⋙ E.inverse) (d ⋙ ProjMod.free A) :=
    (hj.symm.comp_right E.inverse).trans ((MonoidallyIso.assoc d (G ⋙ U) E.inverse).trans
      (((hK.symm.comp_right E.inverse).trans
        ((MonoidallyIso.assoc (ProjMod.free A) K E.inverse).trans
          (((MonoidallyIso.unit E).comp_left _).trans (MonoidallyIso.comp_id _)))).comp_left d))
  have hcV : MonoidallyIso (j ⋙ c ⋙ V) (d ⋙ ProjMod.free A) := h₁.trans (h₂.trans (h₃.trans h₄))
  have hjc : MonoidallyIso (j ⋙ c) (freeOn d _ hd ⋙ q) := by
    refine MonoidallyIso.of_comp_right V ?_
    exact (MonoidallyIso.assoc _ _ _).trans
      (hcV.trans (hqV.symm.trans (MonoidallyIso.assoc _ _ _).symm))
  let Q : LocalModules A ≌ RevBraided S.FullSubcategory := q.asEquivalence
  let _ : Q.functor.Braided := toCentralizerBraided hsep
  let _ : Q.inverse.Braided := CatLib.inverseBraided Q
  have : Q.IsMonoidal := isMonoidal_inverseMonoidal Q
  have : Q.functor.Additive := toCentralizer_additive hsep
  have : Q.functor.Linear ℂ := toCentralizer_linear ℂ hsep
  have : AdmitsFusion ℂ (LocalModules A) := LocalModules.isFusion_of_isNondegenerate ℂ hP hA
  have : E.functor.Additive := ‹K.Additive›
  have : E.functor.Linear ℂ := ‹K.Linear ℂ›
  have : Z.Additive :=
    ⟨fun {_ _ f g} => (Center.forget _).map_injective (E.inverse.map_add (f := f.f) (g := g.f))⟩
  have : Z.Linear ℂ := ⟨fun f r => (Center.forget _).map_injective (E.inverse.map_smul r f.f)⟩
  have : c.Additive := RevBraided.lift_additive S w' hw'
  have : c.Linear ℂ := RevBraided.lift_linear S w' hw'
  have hA0 : 0 < FPdim A ^ 2 := pow_pos (zero_lt_one.trans_le
    (FrobeniusPerron.one_le_FPdim ℂ A fun h => by
      have h1 : Subsingleton (𝟙_ P ⟶ A) := ⟨fun f g => h.eq_of_tgt f g⟩
      exact zero_ne_one ((Module.finrank_zero_of_subsingleton (R := ℂ)).symm.trans hA.2.2))) 2
  have : (c ⋙ Q.inverse).EssSurj := by
    refine essSurj_of_FPdimCat_le ℂ (c ⋙ Q.inverse) (le_of_mul_le_mul_right ?_ hA0)
    rwa [LocalModules.FPdimCat_mul_FPdim_sq ℂ hP hA]
  apply LinearBraidedEquivalence.Over.symm
  refine LinearBraidedEquivalence.Over.iff_exists_functor.mpr ⟨c ⋙ Q.inverse, inferInstance, { }, inferInstance,
    inferInstance, ?_⟩
  exact (MonoidallyIso.assoc j c Q.inverse).symm.trans ((hjc.comp_right Q.inverse).trans
    ((MonoidallyIso.assoc _ Q.functor Q.inverse).trans (((MonoidallyIso.unit Q).comp_left _).trans
      (MonoidallyIso.comp_id _))))

end CatLib.LocalModules
