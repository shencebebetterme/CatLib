/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:41:36 +08:00
-/
module

public import CatLib.TwoCategory.Local.TwoVect.Basic

/-! # Transport of module braidings

Faithful module functors reflect the two coherence laws.
Fully faithful module functors also pull back any module braiding.
Each edge of the two source diagrams is compared with the corresponding
target edge by the lineator, or by a composite of two lineators.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect.ActionIso
open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

variable {M N : Type*} [Category* M] [Category* N] {F : M ⥤ N}

/-- A square comparing an isomorphism `f` with `g` via vertical sides
`i,j`, using the image of `f` under a functor. -/
private def Square (F : M ⥤ N) {a b : M} {x y : N} (i : x ≅ F.obj a) (j : y ≅ F.obj b)
    (f : a ≅ b) (g : x ≅ y) : Prop :=
  i.hom ≫ F.map f.hom = g.hom ≫ j.hom

section Squares
variable {a b c : M} {x y z : N} {i : x ≅ F.obj a} {j : y ≅ F.obj b} {l : z ≅ F.obj c}
    {f f' : a ≅ b} {g g' : x ≅ y} {p : b ≅ c} {q : y ≅ z}

private theorem Square.trans (h : Square F i j f g) (k : Square F j l p q) :
    Square F i l (f ≪≫ p) (g ≪≫ q) := by
  unfold Square at *
  rw [Iso.trans_hom, Iso.trans_hom, Functor.map_comp, ← Category.assoc, h, Category.assoc,
    k, Category.assoc]

private theorem Square.symm (h : Square F i j f g) : Square F j i f.symm g.symm := by
  unfold Square at *
  apply (cancel_epi g.hom).mp
  rw [← Category.assoc, ← h, Category.assoc, ← Functor.map_comp, Iso.symm_hom, Iso.symm_hom,
    Iso.hom_inv_id, F.map_id, Category.comp_id, Iso.hom_inv_id_assoc]

private theorem Square.map_eq (h : Square F i j f g)
    (k : Square F i j f' g') (e : g = g') : F.map f.hom = F.map f'.hom := by
  subst g'
  unfold Square at h k
  exact (cancel_epi i.hom).mp (h.trans k.symm)

end Squares

variable {C : Type*} [Category* C] [MonoidalCategory C]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N] [F.LeftLinear C]
    (ff : F.FullyFaithful) (s : ActionIso C N)

/-- The natural isomorphism of bifunctors defined by the lineator. -/
def pairLineator (C : Type*) [Category* C] [MonoidalCategory C]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N] (F : M ⥤ N) [F.LeftLinear C] :
    (𝟭 C).prod F ⋙ actionPairs C N ≅ actionPairs C M ⋙ F :=
  NatIso.ofComponents (fun p => μₗIso F p.1 p.2) (by
    rintro ⟨X,m⟩ ⟨Y,n⟩ ⟨a,f⟩
    change (a ⊵ₗ F.obj m ≫ Y ⊴ₗ F.map f) ≫ μₗ F Y n =
      μₗ F X m ≫ F.map (a ⊵ₗ m ≫ Y ⊴ₗ f)
    rw [Functor.map_comp, Category.assoc, μₗ_naturality_right, μₗ_naturality_left_assoc])

/-- Pull back the automorphism along the fully faithful module functor. -/
def pullback : ActionIso C M :=
  (ff.whiskeringRight (C × M)).preimageIso
    ((pairLineator C F).symm ≪≫ Functor.isoWhiskerLeft ((𝟭 C).prod F) s ≪≫ pairLineator C F)

/-- The defining equation of the lifted module braiding. -/
theorem pullback_app (X : C) (m : M) :
    μₗ F X m ≫ F.map ((pullback ff s).hom.app (X,m)) =
      s.hom.app (X,F.obj m) ≫ μₗ F X m := by
  change μₗ F X m ≫ F.map (ff.preimage ((μₗIso F X m).inv ≫
    s.hom.app (X,F.obj m) ≫ μₗ F X m)) = _
  rw [ff.map_preimage]
  exact (μₗIso F X m).hom_inv_id_assoc _

private def nested (F : M ⥤ N) [F.LeftLinear C] (X Y : C) (m : M) :
    X ⊙ₗ (Y ⊙ₗ F.obj m) ≅ F.obj (X ⊙ₗ (Y ⊙ₗ m)) :=
  (actionLeft N X).mapIso (μₗIso F Y m) ≪≫ μₗIso F X (Y ⊙ₗ m)

private theorem assoc_square (X Y : C) (m : M) :
    Square F (μₗIso F (X ⊗ Y) m) (nested F X Y m) (αₗ X Y m) (αₗ X Y (F.obj m)) :=
  μₗ_associativity F X Y m

variable (t : ActionIso C M)
  (square : ∀ (X : C) (m : M), μₗ F X m ≫ F.map (t.hom.app (X,m)) =
    s.hom.app (X,F.obj m) ≫ μₗ F X m)

include square in
private theorem outer_square (X Y : C) (m : M) :
    Square F (nested F X Y m) (nested F X Y m) (t.app (X, Y ⊙ₗ m))
      (s.app (X,Y ⊙ₗ F.obj m)) := by
  change (X ⊴ₗ μₗ F Y m ≫ μₗ F X (Y ⊙ₗ m)) ≫ F.map (t.hom.app (X,Y ⊙ₗ m)) =
    s.hom.app (X,Y ⊙ₗ F.obj m) ≫ X ⊴ₗ μₗ F Y m ≫ μₗ F X (Y ⊙ₗ m)
  have e := s.hom.naturality (𝟙 X ×ₘ μₗ F Y m)
  change (𝟙 X ⊵ₗ _ ≫ X ⊴ₗ μₗ F Y m) ≫ s.hom.app (X,F.obj (Y ⊙ₗ m)) =
    s.hom.app (X,Y ⊙ₗ F.obj m) ≫ 𝟙 X ⊵ₗ _ ≫ X ⊴ₗ μₗ F Y m at e
  simp only [id_actionHomLeft, Category.id_comp] at e
  rw [Category.assoc, square, ← Category.assoc, e, Category.assoc]
  erw [Category.id_comp]

include square in
private theorem inner_square (X Y : C) (m : M) :
    Square F (nested F X Y m) (nested F X Y m)
      ((actionLeft M X).mapIso (t.app (Y,m)))
      ((actionLeft N X).mapIso (s.app (Y,F.obj m))) := by
  change (X ⊴ₗ μₗ F Y m ≫ μₗ F X (Y ⊙ₗ m)) ≫
      F.map (X ⊴ₗ t.hom.app (Y,m)) =
    X ⊴ₗ s.hom.app (Y,F.obj m) ≫ X ⊴ₗ μₗ F Y m ≫ μₗ F X (Y ⊙ₗ m)
  rw [Category.assoc, ← μₗ_naturality_right, ← Category.assoc, ← actionHomRight_comp,
    square, actionHomRight_comp, Category.assoc]
  rfl

variable [BraidedCategory C]

private theorem cross_square (X Y : C) (m : M) :
    Square F (μₗIso F (X ⊗ Y) m) (μₗIso F (Y ⊗ X) m) (cross X Y m) (cross X Y (F.obj m)) :=
  (μₗ_naturality_left F (β_ X Y).hom m).symm

/-- Check both diagrams after a jointly faithful family of module functors. -/
theorem laws_of_jointly_faithful {ι : Type*} {D : ι → Type*} [∀ i, Category* (D i)]
    [∀ i, MonoidalLeftAction C (D i)] (F : ∀ i, M ⥤ D i) [∀ i, (F i).LeftLinear C]
    (joint : ∀ {a b : M} {f g : a ⟶ b}, (∀ i, (F i).map f = (F i).map g) → f = g)
    (s : ∀ i, ActionIso C (D i)) (t : ActionIso C M)
    (square : ∀ i (X : C) (m : M), μₗ (F i) X m ≫ (F i).map (t.hom.app (X,m)) =
      (s i).hom.app (X,(F i).obj m) ≫ μₗ (F i) X m)
    (h : ∀ i, (s i).BraidingLaws) : t.BraidingLaws where
  unit m := by
    apply Iso.ext
    apply joint
    intro i
    apply (cancel_epi (μₗ (F i) (𝟙_ C) m)).mp
    have e := congrArg Iso.hom ((h i).unit ((F i).obj m))
    change (s i).hom.app (𝟙_ C,(F i).obj m) = 𝟙 _ at e
    change μₗ (F i) (𝟙_ C) m ≫ (F i).map (t.hom.app (𝟙_ C,m)) = _ ≫ (F i).map (𝟙 _)
    erw [(square i), e, (F i).map_id, Category.comp_id, Category.id_comp]
  slide X Y m := by
    apply Iso.ext
    apply joint
    intro i
    have a := assoc_square (F := (F i)) X Y m
    have b := assoc_square (F := (F i)) Y X m
    have p := cross_square (F := (F i)) X Y m
    have q := cross_square (F := (F i)) Y X m
    exact Square.map_eq ((outer_square (s i) t (square i) X Y m).trans
        (a.symm.trans (q.symm.trans b)))
      (a.symm.trans (p.trans (b.trans (inner_square (s i) t (square i) Y X m))))
      ((h i).slide X Y ((F i).obj m))
  tensor X Y m := by
    apply Iso.ext
    apply joint
    intro i
    have a := assoc_square (F := (F i)) Y X m
    have p := cross_square (F := (F i)) X Y m
    have q := cross_square (F := (F i)) Y X m
    have z : Square (F i) (μₗIso (F i) (X ⊗ Y) m) (μₗIso (F i) (X ⊗ Y) m)
        (t.app (X ⊗ Y,m)) ((s i).app (X ⊗ Y,(F i).obj m)) := (square i) _ _
    exact Square.map_eq (z.trans (p.trans a))
      (q.symm.trans (a.trans ((inner_square (s i) t (square i) Y X m).trans (outer_square (s i) t (square i) Y X m))))
      ((h i).tensor X Y ((F i).obj m))


include square in
/-- A faithful module functor detects both holonomy diagrams. -/
theorem laws_of_faithful [F.Faithful] (h : s.BraidingLaws) : t.BraidingLaws :=
  laws_of_jointly_faithful (D := fun _ : Unit => N) (fun _ => F)
    (fun e => F.map_injective (e ())) (fun _ => s) t (fun _ => square) (fun _ => h)

theorem pullback_laws (h : s.BraidingLaws) : (pullback ff s).BraidingLaws := by
  let := ff.faithful
  exact laws_of_faithful s _ (pullback_app ff s) h

end CatLib.TwoCategory.TwoVect.ActionIso
