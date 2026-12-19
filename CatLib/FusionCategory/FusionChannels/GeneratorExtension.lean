/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:49:13 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.TowerFullness
public import CatLib.FusionCategory.FusionChannels.SimpleCoherence

/-! # Extending an intertwiner on an additive generator -/

@[expose] public section
noncomputable section
namespace CatLib.TensorLink
open CategoryTheory MonoidalCategory Category
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
set_option backward.defeqAttrib.useBackward true
variable {k : Type} [Field k] [IsAlgClosed k]
    {C D : Type*} [Category.{0} C] [FusionCategory k C] [Category.{0} D] [FusionCategory k D]
    {F : C ⥤ D} [F.Additive] [F.Linear k] {X Y : C} {X' Y' : D}
    {P : TensorLink F X X'} {Q : TensorLink F Y Y'}
open ChannelComparison.Labels
set_option backward.isDefEq.respectTransparency false

/-- Every simple is a direct summand. -/
def Covers {C : Type*} [Category* C] [Abelian C] (X : C) :=
  ∀ i : SimpleClass C, Nonempty (Retract i.rep X)

omit [IsAlgClosed k] in
theorem Covers.test (h : Covers X) (G : C ⥤ D) [G.Additive]
    {T : D} {f g : G.obj Y ⟶ T}
    (eq : ∀ a : X ⟶ Y, G.map a ≫ f = G.map a ≫ g) : f = g := by
  apply Semisimple.map_ext_simple G (IsMultifusionCategory.semisimple (k := k) Y)
  intro i a
  obtain ⟨r⟩ := h i
  have b := G.map r.i ≫= eq (r.r ≫ a)
  rwa [← assoc,← assoc,← G.map_comp,r.retract_assoc] at b

private theorem restrictIso {A B : Type*} [Category* A] [Category* B] (G H : A ⥤ B)
    {W Z : A} (u : G.obj W ≅ H.obj W)
    (t : ∀ f : W ⟶ W, G.map f ≫ u.hom = u.hom ≫ H.map f)
    (r : Retract Z W) :
    ∃ v : G.obj Z ≅ H.obj Z, ∀ a : Z ⟶ W, G.map a ≫ u.hom = v.hom ≫ H.map a := by
  have s (f : W ⟶ W) : H.map f ≫ u.inv = u.inv ≫ G.map f := by
    rw [Iso.eq_inv_comp,← assoc,Iso.comp_inv_eq,← t]
  refine ⟨⟨G.map r.i ≫ u.hom ≫ H.map r.r,H.map r.i ≫ u.inv ≫ G.map r.r,?_,?_⟩,?_⟩
  · simp only [assoc]
    rw [← H.map_comp_assoc,reassoc_of% (s _),Iso.hom_inv_id_assoc,
      ← G.map_comp,← G.map_comp,assoc,r.retract_assoc,r.retract,G.map_id]
  · simp only [assoc]
    rw [← G.map_comp_assoc,reassoc_of% (t _),Iso.inv_hom_id_assoc,
      ← H.map_comp,← H.map_comp,assoc,r.retract_assoc,r.retract,H.map_id]
  · intro a
    change _ = (G.map r.i ≫ u.hom ≫ H.map r.r) ≫ H.map a
    rw [assoc,assoc,← H.map_comp,← t,← assoc,← G.map_comp,r.retract_assoc]

variable (e : 𝟙_ D ≅ F.obj (𝟙_ C))

theorem extend (c : Covers X) (h : P.FullPair P) :
    ∃ u : curriedTensorPre F ≅ curriedTensorPost F,
      ∀ A, (u.hom.app A).app X = (P.μ e A).hom := by
  have p (i j : SimpleClass C) :
      ∃ v : F.obj i.rep ⊗ F.obj j.rep ≅ F.obj (i.rep ⊗ j.rep),
        ∀ a : j.rep ⟶ X, F.obj i.rep ◁ F.map a ≫ (P.μ e i.rep).hom =
          v.hom ≫ F.map (i.rep ◁ a) :=
    restrictIso (F ⋙ tensorLeft (F.obj i.rep)) (tensorLeft i.rep ⋙ F)
      (P.μ e i.rep) (fun f => (h f).natural e _) (c j).some
  choose a ha using p
  let s := split_of_isAlgClosed C k
  let ss := IsMultifusionCategory.semisimple (C := C) (k := k)
  let u := Semisimple.tensorComparison k F s ss a
  have b (x y : SimpleClass C) : (u.hom.app x.rep).app y.rep = (a x y).hom := by
    unfold u Semisimple.tensorComparison
    let (X : C) : ((curriedTensorPre F).obj X).Additive := inferInstanceAs (F ⋙ tensorLeft (F.obj X)).Additive
    let (X : C) : ((curriedTensorPost F).obj X).Additive := inferInstanceAs ((tensorLeft X) ⋙ F).Additive
    let (X : C) : ((curriedTensorPre F).obj X).Linear k := inferInstanceAs ((F ⋙ tensorLeft (F.obj X)).Linear k)
    let (X : C) : ((curriedTensorPost F).obj X).Linear k := inferInstanceAs (((tensorLeft X) ⋙ F).Linear k)
    apply Semisimple.bilinearIso_hom_app
  have w (i : SimpleClass C) : (u.hom.app i.rep).app X = (P.μ e i.rep).hom := by
    apply Semisimple.map_ext_simple (F ⋙ tensorLeft (F.obj i.rep)) (ss X)
    intro j f
    refine (natR F u i.rep f).trans ?_
    change (u.hom.app _).app _ ≫ _ = _
    rw [b]
    exact (ha i j f).symm
  refine ⟨u,fun A => ?_⟩
  apply Semisimple.map_ext_simple (F ⋙ tensorRight (F.obj X)) (ss A)
  intro i f
  refine (natL F u f X).trans ?_
  change (u.hom.app _).app _ ≫ _ = _
  rw [w]
  exact (P.μ_natural e f).symm

omit [IsAlgClosed k] [F.Linear k] in
theorem compatible (c : Covers X) (h : P.FullPair Q)
    (u : curriedTensorPre F ≅ curriedTensorPost F)
    (t : ∀ A, (u.hom.app A).app X = (P.μ e A).hom) (A : C) :
    (u.hom.app A).app Y = (Q.μ e A).hom := by
  apply c.test (F ⋙ tensorLeft (F.obj A))
  intro f
  refine (natR F u A f).trans ?_
  change (u.hom.app A).app X ≫ _ = _
  rw [t]
  exact ((h f).natural e A).symm

end CatLib.TensorLink
