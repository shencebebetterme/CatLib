module

public import CatLib.FusionCategory.GeneratorInterchange.Extension
public import CatLib.CategoryTheory.Semisimple.GradedEquivalence
public import papers.MoritaClassification.Ten.Presentation
public import papers.MoritaClassification.Adjacent.Universal

/-! # Comparing the generator translations in two Hecke presentations

Each multiplicity-free generator step gives a distinguished splitting.
A linear functor preserving the labels can therefore be compared to
translation by the corresponding generator.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.RankTen.Path.Recognition
open CategoryTheory MonoidalCategory MonoidalPreadditive Actions GeneratorInterchange
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

universe u
variable {C D : Type u} [Category.{0} C] [Category.{0} D] [FusionCategory ℂ C] [FusionCategory ℂ D]
    {H : HeckeRules C} {K : HeckeRules D}

/-- A multiplicity-free list of summands. -/
structure Split (H : HeckeRules C) (p : Label → Prop) (X : C) where
  into : ∀ i, atLabel H.e i ⟶ X
  out : ∀ i, X ⟶ atLabel H.e i
  section_map : ∀ i, p i → into i ≫ out i = 𝟙 _
  dim : ∀ i, Module.finrank ℂ (atLabel H.e i ⟶ X) = if p i then 1 else 0

namespace Split
variable {p : Label → Prop} {X : C} {Y : D} (a : Split H p X)

theorem ext {Z : C} {f g : X ⟶ Z} (h : ∀ i, p i → a.into i ≫ f = a.into i ≫ g) : f = g := by
  apply FusionCenter.hom_ext_from_simple ℂ
  intro i b
  obtain ⟨i,rfl⟩ := H.e.surjective i
  apply (cancel_epi (atIso H.e H.unit i).hom).mp
  rw [← Category.assoc,← Category.assoc]
  generalize (atIso H.e H.unit i).hom ≫ b = t
  have d := a.dim i
  by_cases s : p i
  · rw [ite_eq_left s] at d
    have nz : a.into i ≠ 0 := by
      let := Simple.of_iso (atIso H.e H.unit i)
      intro z
      have u := a.section_map i s
      rw [z,Limits.zero_comp] at u
      exact id_nonzero _ u.symm
    obtain ⟨r,rfl⟩ := exists_smul_eq_of_finrank_eq_one d nz t
    rw [Linear.smul_comp,Linear.smul_comp,h i s]
  rw [ite_eq_right s] at d
  have := Module.finrank_zero_iff.mp d
  rw [Subsingleton.elim t 0,Limits.zero_comp,Limits.zero_comp]

theorem apart (i j : Label) (ne : i ≠ j) : a.into i ≫ a.out j = 0 := by
  let := Simple.of_iso (atIso H.e H.unit i)
  let := Simple.of_iso (atIso H.e H.unit j)
  by_contra nz
  let := isIso_of_hom_simple nz
  let e := (atIso H.e H.unit i).symm ≪≫ asIso (a.into i ≫ a.out j) ≪≫ atIso H.e H.unit j
  have q := SimpleClass.of_eq_iff.mpr ⟨e⟩
  rw [SimpleClass.of_rep,SimpleClass.of_rep] at q
  exact ne (H.e.injective q)

theorem resolve : ∑ i ∈ Finset.univ.filter p, a.out i ≫ a.into i = 𝟙 X := by
  apply a.ext
  intro i hi
  rw [Preadditive.comp_sum,Finset.sum_eq_single_of_mem i (by simp [hi]),
    ← Category.assoc,a.section_map i hi,Category.id_comp,Category.comp_id]
  intro j _ ne
  rw [← Category.assoc,a.apart i j ne.symm,Limits.zero_comp]

theorem map_ext (G : C ⥤ D) [G.Additive] {f g : G.obj X ⟶ Y}
    (h : ∀ i, p i → G.map (a.into i) ≫ f = G.map (a.into i) ≫ g) : f = g := by
  rw [← Category.id_comp f,← Category.id_comp g,← G.map_id,← a.resolve,
    G.map_sum,Preadditive.sum_comp,Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i hi => by
    rw [G.map_comp,Category.assoc,Category.assoc,h i (Finset.mem_filter.mp hi).2]

variable (b : Split K p Y) (F : C ⥤ D) [F.Additive]
    (e : ∀ i, atLabel K.e i ≅ F.obj (atLabel H.e i))

def forward : Y ⟶ F.obj X :=
  ∑ i ∈ Finset.univ.filter p, b.out i ≫ (e i).hom ≫ F.map (a.into i)

def backward : F.obj X ⟶ Y :=
  ∑ i ∈ Finset.univ.filter p, F.map (a.out i) ≫ (e i).inv ≫ b.into i

omit [F.Additive] in
theorem enter (i : Label) (hi : p i) :
    b.into i ≫ a.forward b F e = (e i).hom ≫ F.map (a.into i) := by
  rw [forward,Preadditive.comp_sum,Finset.sum_eq_single_of_mem i (by simp [hi]),
    ← Category.assoc,b.section_map i hi,Category.id_comp]
  intro j _ ne
  rw [← Category.assoc,b.apart i j ne.symm,Limits.zero_comp]

theorem leave (i : Label) (hi : p i) :
    F.map (a.into i) ≫ a.backward b F e = (e i).inv ≫ b.into i := by
  rw [backward,Preadditive.comp_sum,Finset.sum_eq_single_of_mem i (by simp [hi]),
    ← Category.assoc,← F.map_comp,a.section_map i hi,F.map_id,Category.id_comp]
  intro j _ ne
  rw [← Category.assoc,← F.map_comp,a.apart i j ne.symm,F.map_zero,Limits.zero_comp]

def compare : Y ≅ F.obj X where
  hom := a.forward b F e
  inv := a.backward b F e
  hom_inv_id := by
    apply b.ext
    intro i hi
    rw [← Category.assoc,a.enter b F e i hi,Category.assoc,a.leave b F e i hi,
      Iso.hom_inv_id_assoc,Category.comp_id]
  inv_hom_id := by
    apply a.map_ext F
    intro i hi
    rw [← Category.assoc,a.leave b F e i hi,Category.assoc,a.enter b F e i hi,
      Iso.inv_hom_id_assoc,Category.comp_id]

end Split
variable (H) (P : Presentation H.e H.unit)

private theorem left_count : ∀ c x j, rank24.paths (word x) (generator c) j =
    if j ∈ fwd (some c) x then 1 else 0 := by decide +kernel

private theorem right_count : ∀ r x j, rank24.N r x j =
    if rgt r x j then 1 else 0 := by decide +kernel

def left (c : Color) (x : Label) : Split H (fun j => j ∈ fwd (some c) x)
    ((H.gen c).rep ⊗ atLabel H.e x) where
  into j := (P.E c).inc x j .tip
  out j := (P.E c).proj x j .tip
  section_map j hj := by
    have h : ok (.leaf (some c)) x j .tip := by simpa [ok] using hj
    exact ((P.E c).dual _ _ _ _ h h).trans (ite_eq_left rfl)
  dim j := by
    let := SimpleClass.fintype ℂ C
    have laws := categoryTable_laws ℂ H.e
    rw [← H.unit,H.e.symm_apply_apply] at laws
    refine (Linear.homCongr ℂ (atIso H.e H.unit _) ((H.gen c).rep ◁ᵢ
      atIso H.e H.unit _)).finrank_eq.trans ?_
    refine (table_eq_paths laws H.fusion _ _ _).trans ((left_count c x j).trans ?_)
    split <;> simp_all

def right (r : Color) (x : Label) : Split H (rgt r x)
    (atLabel H.e x ⊗ (H.gen r).rep) where
  into := P.R.into r x
  out := P.R.out r x
  section_map := P.R.split r x
  dim j := by
    refine (Linear.homCongr ℂ (atIso H.e H.unit _) ((atIso H.e H.unit _) ▷ᵢ
      (H.gen r).rep)).finrank_eq.trans ?_
    refine (H.fusion x r j).trans ((right_count r x j).trans ?_)
    split <;> simp_all

section
variable (F G : C ⥤ D) [F.Additive] [G.Additive] [F.Linear ℂ] [G.Linear ℂ]
    (v : ∀ x, F.obj (atLabel H.e x) ≅ G.obj (atLabel H.e x))

def liftAt (i : SimpleClass C) : F.obj i.rep ≅ G.obj i.rep :=
  let x := H.e.symm i
  let a := atIso H.e H.unit x ≪≫ eqToIso (congrArg SimpleClass.rep (H.e.apply_symm_apply i))
  F.mapIso a.symm ≪≫ v x ≪≫ G.mapIso a

def lift : F ≅ G :=
  Semisimple.isoOfSimpleComponents ℂ (split_of_isAlgClosed C ℂ)
    (IsMultifusionCategory.semisimple (k := ℂ)) _ _ (liftAt H F G v)

private theorem lift_app (x : Label) :
    (lift H F G v).hom.app (atLabel H.e x) = (v x).hom := by
  let a := atIso H.e H.unit x
  apply (cancel_mono (G.map a.hom)).mp
  rw [← (lift H F G v).hom.naturality]
  unfold lift
  rw [Semisimple.isoOfSimpleComponents_hom_app]
  unfold liftAt
  have q (i : Label) (hi : H.e i = H.e x) :
      F.map a.hom ≫ (F.mapIso (atIso H.e H.unit i ≪≫ eqToIso (congrArg SimpleClass.rep hi)).symm ≪≫
        v i ≪≫ G.mapIso (atIso H.e H.unit i ≪≫ eqToIso (congrArg SimpleClass.rep hi))).hom =
          (v x).hom ≫ G.map a.hom := by
    obtain rfl := H.e.injective hi
    simp [a]
  exact q _ (H.e.apply_symm_apply _)

end
variable (K) (Q : Presentation K.e K.unit) (F : C ⥤ D) [F.Additive] [F.Linear ℂ]
    (e : ∀ i, atLabel K.e i ≅ F.obj (atLabel H.e i))

def lMap (c : Color) : F ⋙ tensorLeft (K.gen c).rep ≅ tensorLeft (H.gen c).rep ⋙ F :=
  lift H _ _ fun x =>
    (K.gen c).rep ◁ᵢ (e x).symm ≪≫ (left H P c x).compare (left K Q c x) F e

def rMap (r : Color) : F ⋙ tensorRight (K.gen r).rep ≅ tensorRight (H.gen r).rep ⋙ F :=
  lift H _ _ fun x =>
    (e x).symm ▷ᵢ (K.gen r).rep ≪≫ (right H P r x).compare (right K Q r x) F e

def l (c : Color) : L F (H.gen c).rep (K.gen c).rep where
  app := (lMap H K P Q F e c).app
  nat f := (lMap H K P Q F e c).hom.naturality f

def r (d : Color) : R F (H.gen d).rep (K.gen d).rep where
  app := (rMap H K P Q F e d).app
  nat f := (rMap H K P Q F e d).hom.naturality f

@[reassoc]
theorem l_enter (c : Color) (x y : Label) (hy : y ∈ fwd (some c) x) :
    (Q.E c).inc x y .tip ≫ (K.gen c).rep ◁ (e x).hom ≫ ((l H K P Q F e c).app (atLabel H.e x)).hom =
    (e y).hom ≫ F.map ((P.E c).inc x y .tip) := by
  simp only [l,lMap,Iso.app_hom,lift_app,Iso.trans_hom,whiskerLeftIso_hom,Iso.symm_hom]
  rw [← whiskerLeft_comp_assoc,Iso.hom_inv_id,whiskerLeft_id,Category.id_comp]
  exact (left H P c x).enter (left K Q c x) F e y hy

@[reassoc]
theorem r_enter (d : Color) (x y : Label) (hy : rgt d x y) :
    Q.R.into d x y ≫ (e x).hom ▷ (K.gen d).rep ≫ ((r H K P Q F e d).app (atLabel H.e x)).hom =
    (e y).hom ≫ F.map (P.R.into d x y) := by
  simp only [r,rMap,Iso.app_hom,lift_app,Iso.trans_hom,whiskerRightIso_hom,Iso.symm_hom]
  rw [← comp_whiskerRight_assoc,Iso.hom_inv_id,id_whiskerRight,Category.id_comp]
  exact (right H P d x).enter (right K Q d x) F e y hy

end CatLib.MoritaClassification.RankTen.Path.Recognition
