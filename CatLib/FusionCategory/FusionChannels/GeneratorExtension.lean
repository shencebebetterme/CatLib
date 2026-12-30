/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:49:13 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.AdjunctionCongruence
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
variable {k : Type*} [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [FusionCategory k C] [Category* D] [FusionCategory k D]
    {F : C ⥤ D} [F.Additive] [F.Linear k] {X Y : C} {X' Y' : D}
    {P : TensorLink F X X'} {Q : TensorLink F Y Y'}
open ChannelComparison.Labels
set_option backward.isDefEq.respectTransparency false

/-- Every simple is a direct summand. -/
def Covers {C : Type*} [Category* C] [Abelian C] (X : C) :=
  ∀ i : SimpleClass C, Nonempty (Retract i.rep X)

omit [IsAlgClosed k] in
theorem test_family {I D : Type*} [Category* D] [Abelian D] (V : I → C)
    (cover : ∀ i : SimpleClass C, ∃ n, Nonempty (Retract i.rep (V n)))
    (G : C ⥤ D) [G.Additive] {T : D} {f g : G.obj Y ⟶ T}
    (eq : ∀ n (a : V n ⟶ Y), G.map a ≫ f = G.map a ≫ g) : f = g := by
  apply Semisimple.map_ext_simple G (IsMultifusionCategory.semisimple (k := k) Y)
  intro i a
  obtain ⟨n,⟨r⟩⟩ := cover i
  have b := G.map r.i ≫= eq n (r.r ≫ a)
  rwa [← assoc,← assoc,← G.map_comp,r.retract_assoc] at b

omit [IsAlgClosed k] in
theorem Covers.test (h : Covers X) (G : C ⥤ D) [G.Additive]
    {T : D} {f g : G.obj Y ⟶ T}
    (eq : ∀ a : X ⟶ Y, G.map a ≫ f = G.map a ≫ g) : f = g :=
  test_family (fun _ : Unit => X) (fun i => ⟨(),h i⟩) G (fun _ => eq)

theorem restrictIso {A B : Type*} [Category* A] [Category* B] (G H : A ⥤ B)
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

section
variable {k : Type*} [Field k]
    {C D : Type*} [Category* C] [Abelian C] [Linear k C]
    [Category* D] [Abelian D] [Linear k D]
    {I : Type*} (V : I → C) (cover : ∀ i : SimpleClass C, ∃ n, Nonempty (Retract i.rep (V n)))

include cover in
theorem _root_.CatLib.Semisimple.extend_family (split : IsSplit k C) (ss : ∀ x : C, IsFiniteSemisimple x)
    (F G : C ⥤ D) [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
    (a : ∀ n, F.obj (V n) ≅ G.obj (V n))
    (h : ∀ n m (f : V n ⟶ V m), F.map f ≫ (a m).hom = (a n).hom ≫ G.map f) :
    ∃ t : F ≅ G, ∀ n, t.hom.app (V n) = (a n).hom := by
  have simple (i : SimpleClass C) : ∃ v : F.obj i.rep ≅ G.obj i.rep,
      ∀ m (f : i.rep ⟶ V m), F.map f ≫ (a m).hom = v.hom ≫ G.map f := by
    obtain ⟨n,⟨r⟩⟩ := cover i
    obtain ⟨v,hv⟩ := TensorLink.restrictIso F G (a n) (h n n) r
    refine ⟨v,fun m f => ?_⟩
    have q := F.map r.i ≫= h n m (r.r ≫ f)
    rwa [← assoc,← F.map_comp,r.retract_assoc,← assoc,hv,assoc,← G.map_comp,r.retract_assoc] at q
  choose v hv using simple
  obtain ⟨t,ht⟩ := Semisimple.iso_from_simples split ss F G v
  refine ⟨t,fun n => ?_⟩
  apply Semisimple.map_ext_simple F (ss _)
  intro i f
  rw [t.hom.naturality,ht,hv]

end

variable (e : 𝟙_ D ≅ F.obj (𝟙_ C))

/-- Normalize a family of translation isomorphisms and extend it in the second variable. -/
theorem extend_family {I : Type*} {V : I → C} {W : I → D}
    (L : ∀ i, TensorLink F (V i) (W i))
    (cover : ∀ i : SimpleClass C, ∃ n, Nonempty (Retract i.rep (V n)))
    (full : ∀ n m, (L n).FullPair (L m)) :
    ∃ u : curriedTensorPre F ≅ curriedTensorPost F,
      ∀ A n, (u.hom.app A).app (V n) = ((L n).μ e A).hom := by
  let T := (curriedTensorPre F).flip
  let S := (curriedTensorPost F).flip
  let : T.Additive := ⟨fun {x y} f g => by
    ext A
    exact (F ⋙ tensorLeft (F.obj A)).map_add⟩
  let : T.Linear k := ⟨fun {x y} f c => by
    ext A
    exact (F ⋙ tensorLeft (F.obj A)).map_smul c f⟩
  let : S.Additive := ⟨fun {x y} f g => by
    ext A
    exact (tensorLeft A ⋙ F).map_add⟩
  let : S.Linear k := ⟨fun {x y} f c => by
    ext A
    exact (tensorLeft A ⋙ F).map_smul c f⟩
  let a (n : I) : T.obj (V n) ≅ S.obj (V n) :=
    NatIso.ofComponents ((L n).μ e) (fun f => (L n).μ_natural e f)
  obtain ⟨t,ht⟩ := Semisimple.extend_family V cover (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k:=k)) T S a
    (fun n m f => NatTrans.ext (funext ((full n m f).natural e)))
  exact ⟨(flipFunctor C C D).mapIso t,fun A n => NatTrans.congr_app (ht n) A⟩

theorem extend (c : Covers X) (h : P.FullPair P) :
    ∃ u : curriedTensorPre F ≅ curriedTensorPost F,
      ∀ A, (u.hom.app A).app X = (P.μ e A).hom := by
  obtain ⟨u,t⟩ := extend_family e (V := fun _ : Unit => X) (W := fun _ => X')
    (fun _ => P) (fun i => ⟨(),c i⟩) (fun _ _ => h)
  exact ⟨u,fun A => t A ()⟩

omit [IsAlgClosed k] [F.Linear k] in
theorem compatible (c : Covers X) (h : P.FullPair Q)
    (u : curriedTensorPre F ≅ curriedTensorPost F)
    (t : ∀ A, (u.hom.app A).app X = (P.μ e A).hom) (A : C) :
    (u.hom.app A).app Y = (Q.μ e A).hom := by
  apply c.test (F ⋙ tensorLeft (F.obj A))
  intro f
  refine (TensorComparison.natR F u A f).trans ?_
  change (u.hom.app A).app X ≫ _ = _
  rw [t]
  exact ((h f).natural e A).symm

end CatLib.TensorLink
