/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:25:34 +08:00
-/
module

public import CatLib.FusionCategory.Witt.PropertyS
public import CatLib.FusionCategory.Witt.CentralImages
public import CatLib.FusionCategory.Witt.AnisotropicProduct
public import CatLib.FusionCategory.BraidedEmbedding

/-! # Detecting a property S factor in a shared tensor image

A nontrivial fusion subcategory of a product of property S categories
contains a displayed factor. Two fully faithful central lifts sharing a
nonunit simple must therefore identify one factor with the reverse of the
other simple category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory ClosedSimpleClasses FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y Z : Model k}

omit [CharZero k] in
/-- A nonunit component forces the whole corresponding factor into the subcategory. -/
theorem Product.right_of_pair (p : Product X Y Z) (y : Y.PropertyS)
    (S : ClosedSimpleClasses k Z.C) (A : X.C) [Simple A] (B : Y.C) [Simple B]
    (ne : ¬ Nonempty (B ≅ 𝟙_ Y.C)) (m : S.property (p.F.obj A ⊗ p.G.obj B)) :
    ∀ U, S.property (p.G.obj U) := by
  let := SimpleClass.fintype k Z.C
  let := (Semisimple.exact_of_semisimple (IsMultifusionCategory.semisimple k) p.G).1
  let := FusionImage.simple k p.F p.ff A
  have t := S.adjoint_right (p.F.obj A) (p.G.obj B) m
  let e := whiskerLeftIso (p.G.obj B)
    (rightDualIso (mapExactPairing p.G B (Bᘁ)) (HasRightDual.exact (X:=p.G.obj B))).symm ≪≫
    Functor.Monoidal.μIso p.G B (Bᘁ)
  have all := y.top_of_adjoint (S.comapTensor p.G) ne
    ((S.comapTensor_property p.G _).mpr (S.property.prop_of_iso e t))
  intro U
  rw [← S.comapTensor_property p.G U,all,property_top]
  trivial

section
variable {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    (F : X.C ⥤ Center B) [F.Braided] [F.Additive] [F.Linear k]
    (G : Y.C ⥤ Center B) [G.Braided] [G.Additive] [G.Linear k]
local notation "f" => (F ⋙ Center.forget B)
local notation "g" => (G ⋙ Center.forget B)

/-- Inclusion of two nontrivial simple images forces equality. Centrality
of the lifts then identifies their braidings with one another's reverses. -/
theorem Model.PropertyS.neg_of_image_le (s : X.PropertyS) (t : Y.PropertyS)
    (ff : (f).FullyFaithful) (gg : (g).FullyFaithful)
    (comm : ∀ V W, Centralizes (F.obj V) (G.obj W))
    (le : ∀ V, (g).essImage ((f).obj V)) : classOf X = -classOf Y := by
  let := SimpleClass.fintype k B
  let := (Semisimple.exact_of_semisimple (IsMultifusionCategory.semisimple k) (g)).1
  let := gg.full
  let := gg.faithful
  let S := FusionImage.classes k (f) ff
  obtain ⟨V,sv,nv⟩ := s.exists_nonunit
  obtain ⟨W,⟨e⟩⟩ := le V
  let := FusionImage.simple k (f) ff V
  let : Simple ((g).obj W) := Simple.of_iso e
  let := (g).simple_of_simple_obj W
  have nw : ¬ Nonempty (W ≅ 𝟙_ Y.C) := fun ⟨w⟩ =>
    nv ⟨ff.preimageIso (e.symm ≪≫ (g).mapIso w ≪≫ (Functor.Monoidal.εIso (g)).symm ≪≫
      Functor.Monoidal.εIso (f))⟩
  have all := t.top_of_simple (S.comapTensor (g)) nw
    ((S.comapTensor_property (g) _).mpr
      ((FusionImage.property k (f) ff _).mpr ⟨V,⟨e.symm⟩⟩))
  apply (s.neg_iff t).mpr
  apply FusionCenter.equivalent_of_common_image k F G ff gg comm
  intro U
  constructor
  · rintro ⟨A,⟨a⟩⟩
    obtain ⟨D,⟨b⟩⟩ := le A
    exact ⟨D,⟨b ≪≫ a⟩⟩
  rintro ⟨D,⟨b⟩⟩
  apply (FusionImage.property k (f) ff _).mp
  apply S.property.prop_of_iso b
  rw [← S.comapTensor_property (g) D,all,property_top]
  trivial

end

namespace PropertySProduct

/-- A finite list of categories of property S. -/
def Letters (L : List (Model k)) : Prop := ∀ X ∈ L, X.PropertyS

/-- Inverse classes do not occur at two different positions. -/
def Reduced (L : List (Model k)) : Prop :=
  L.Pairwise fun X Y => classOf X ≠ -classOf Y

variable {L : List (Model k)}

omit [CharZero k] in
/-- A nontrivial closed subcategory of a product of property S factors
contains one of the factors as a braided subcategory. -/
theorem Letters.factor (l : Letters L) (S : ClosedSimpleClasses k (Model.tensorList L).C)
    (V : (Model.tensorList L).C) [Simple V]
    (ne : ¬ Nonempty (V ≅ 𝟙_ _)) (m : S.property V) :
    ∃ U ∈ L, ∃ E : LinearBraidedEmbedding k U.C (Model.tensorList L).C,
      ∀ W, S.property (E.F.obj W) := by
  induction L with
  | nil =>
    let : Simple (𝟙_ (Model.tensorList (k:=k) []).C) := FusionCategory.simpleUnit k
    have e := (fusionGlobalFPDim_eq_one_iff_unitClass k).mp
      (FiniteVectorSpaces.fusionGlobalFPDim_eq_one k) (SimpleClass.of V)
    exact (ne (SimpleClass.of_eq_iff.mp e)).elim
  | cons X L ih =>
    let U := Model.tensorList L
    let Z := Model.tensorList (X :: L)
    let p : Product U X Z := U.tensorProduct X
    let := SimpleClass.fintype k Z.C
    obtain ⟨i,⟨a⟩⟩ := SimpleClass.exists_iso_rep V inferInstance
    obtain ⟨⟨b,c⟩,rfl⟩ := p.simplePairs.1.surjective i
    let e := a ≪≫ p.simplePairs.2 b c
    by_cases u : Nonempty (c.rep ≅ 𝟙_ X.C)
    · obtain ⟨t⟩ := u
      let v := e ≪≫ tensorIso (Iso.refl _) (p.G.mapIso t ≪≫
        (Functor.Monoidal.εIso p.G).symm) ≪≫ ρ_ _
      have nb : ¬ Nonempty (b.rep ≅ 𝟙_ U.C) := fun ⟨w⟩ =>
        ne ⟨v ≪≫ p.F.mapIso w ≪≫ (Functor.Monoidal.εIso p.F).symm⟩
      let := (Semisimple.exact_of_semisimple (IsMultifusionCategory.semisimple k) p.F).1
      obtain ⟨Y,h,E,inside⟩ := ih (fun Y h => l Y (List.mem_cons_of_mem _ h))
        (S.comapTensor p.F) b.rep nb ((S.comapTensor_property p.F _).mpr
          (S.property.prop_of_iso v m))
      exact ⟨Y,List.mem_cons_of_mem _ h,E.trans { F := p.F,ff := p.ff },
        fun W => (S.comapTensor_property p.F _).mp (inside W)⟩
    exact ⟨X,by simp,{ F := p.G,ff := p.gg },
      p.right_of_pair (l X (by simp)) S b.rep c.rep u (S.property.prop_of_iso e m)⟩

/-- The only obstruction to adjoining a simple factor is an inverse
among the displayed factors of the old product. -/
theorem Letters.step (l : Letters L) (s : X.PropertyS)
    (a : IsCompletelyAnisotropic k (Model.tensorList L).C)
    (free : ∀ Y ∈ L, classOf X ≠ -classOf Y)
    (p : Product (Model.tensorList L) X Z) : IsCompletelyAnisotropic k Z.C := by
  apply p.anisotropic_of_disjoint a s.anisotropic
  intro B c b F brF addF linF G brG addG linG ff gg comm V W sv sw e
  by_contra nv
  let f := F ⋙ Center.forget B
  let g := G ⋙ Center.forget B
  let := SimpleClass.fintype k B
  let := (Semisimple.exact_of_semisimple (IsMultifusionCategory.semisimple k) f).1
  let S := FusionImage.classes k g gg
  obtain ⟨Y,m,E,inside⟩ := l.factor (S.comapTensor f) V nv
    ((S.comapTensor_property f _).mpr ((FusionImage.property k g gg _).mpr ⟨W,⟨e.symm⟩⟩))
  have q := Model.PropertyS.neg_of_image_le (X:=Y) (Y:=X) (E.F ⋙ F) G (l Y m) s
    (E.ff.comp ff) gg (fun A => comm (E.F.obj A)) (fun A =>
      (FusionImage.property k g gg _).mp ((S.comapTensor_property f _).mp (inside A)))
  exact free Y m (by rw [q,neg_neg])

theorem anisotropic (l : Letters L) (r : Reduced L) :
    IsCompletelyAnisotropic k (Model.tensorList L).C := by
  induction L with
  | nil =>
    apply anisotropic_of_lt_four (X:=Model.tensorList [])
    rw [Model.tensorList_dim]
    norm_num
  | cons X L ih =>
    obtain ⟨free,red⟩ := List.pairwise_cons.mp r
    have letters : Letters L := fun Y m => l Y (List.mem_cons_of_mem _ m)
    exact letters.step (l X List.mem_cons_self) (ih letters red) free
      ((Model.tensorList L).tensorProduct X)

end PropertySProduct
end CatLib.Witt
