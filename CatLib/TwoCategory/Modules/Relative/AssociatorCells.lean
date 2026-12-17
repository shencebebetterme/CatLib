/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:00:26 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.AssociatorNaturality

/-! # The associator is natural on bimodule transformations -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory Bicategory MonoidalCategory MonoidalOpposite Functor.LaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {A B C D : Type (u+1)}
    [Category.{u} A] [Category.{u} B] [Category.{u} C] [Category.{u} D]
    [FusionCategory k A] [FusionCategory k B] [FusionCategory k C] [FusionCategory k D]
    {M M' : FiniteSemisimpleBimoduleCategory.{u+1,u} k A B}
    {N N' : FiniteSemisimpleBimoduleCategory.{u+1,u} k B C}
    {P P' : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D}
    (F : M ⟶ M') (G : N ⟶ N') (H : P ⟶ P')

section
variable {F G} {F' : M ⟶ M'} {G' : N ⟶ N'} {m : M.carrier} {n : N.carrier}
    {x y : M'.carrier} {q r : N'.carrier}
    {a : F.obj.toFunctor.obj m ≅ x} {b : F'.obj.toFunctor.obj m ≅ y}
    {c : G.obj.toFunctor.obj n ≅ q} {d : G'.obj.toFunctor.obj n ≅ r}
    {α : F ⟶ F'} {β : G ⟶ G'} {f : x ⟶ y} {g : q ⟶ r}

/-- Value of a transformation in specified coordinates on its two endpoints. -/
def TransportsCell (α : F ⟶ F') (a : F.obj.toFunctor.obj m ≅ x)
    (b : F'.obj.toFunctor.obj m ≅ y) (f : x ⟶ y) : Prop :=
  α.hom.hom.app m ≫ b.hom = a.hom ≫ f

omit [IsAlgClosed k] [CharZero k] in
theorem TransportsCell.image (α : F ⟶ F') (m : M.carrier) :
    TransportsCell α (Iso.refl _) (Iso.refl _) (α.hom.hom.app m) :=
  (Category.comp_id _).trans (Category.id_comp _).symm

/-- Tensor the values of two transformations on exterior factors. -/
theorem TransportsCell.pair (l : TransportsCell α a b f) (t : TransportsCell β c d g) :
    TransportsCell (tensorMap₂ (M.relativeTensor N) (M'.relativeTensor N') α β)
      (tensorPoint F G a c) (tensorPoint F' G' b d)
      ((M'.relativeTensor N').tensor.obj.toFunctor.map (f ×ₘ g)) := by
  unfold TransportsCell tensorPoint
  rw [Iso.trans_hom, Iso.trans_hom, tensorMap₂_app_assoc, Category.assoc]
  let B' := (M'.relativeTensor N').tensor.obj.toFunctor
  erw [← B'.map_comp, ← B'.map_comp]
  exact congrArg (_ ≫ ·) (congrArg B'.map (Prod.ext l t))

variable {Z : FiniteSemisimpleBimoduleCategory.{u+1,u} k A B}

omit [IsAlgClosed k] [CharZero k] in
theorem TransportsCell.post {J : M' ⟶ Z} {z z' : Z.carrier}
    {i : J.obj.toFunctor.obj x ≅ z} {j : J.obj.toFunctor.obj y ≅ z'} {k : z ⟶ z'}
    (l : TransportsCell α a b f) (r : Transports J i j f k) :
    TransportsCell (α ▷ J) (compPoint F J a i) (compPoint F' J b j) k := by
  unfold TransportsCell at l ⊢
  unfold Transports at r
  change J.obj.toFunctor.map (α.hom.hom.app m) ≫ J.obj.toFunctor.map b.hom ≫ j.hom =
    (J.obj.toFunctor.map a.hom ≫ i.hom) ≫ k
  rw [← J.obj.toFunctor.map_comp_assoc, l, J.obj.toFunctor.map_comp, Category.assoc, r, Category.assoc]

omit [IsAlgClosed k] [CharZero k] in
theorem TransportsCell.pre (l : TransportsCell α a b f) {J : Z ⟶ M} {z : Z.carrier}
    (e : J.obj.toFunctor.obj z ≅ m) :
    TransportsCell (J ◁ α) (compPoint J F e a) (compPoint J F' e b) f := by
  unfold TransportsCell at l ⊢
  change α.hom.hom.app _ ≫ F'.obj.toFunctor.map e.hom ≫ b.hom =
    (F.obj.toFunctor.map e.hom ≫ a.hom) ≫ f
  rw [← α.hom.hom.naturality_assoc, l, Category.assoc]

omit [IsAlgClosed k] [CharZero k] in
theorem TransportsCell.compare {J J' : M ⟶ M'} {s : J ⟶ J'}
    {i : J.obj.toFunctor.obj m ≅ x} {j : J'.obj.toFunctor.obj m ≅ y}
    (l : TransportsCell α a b f) (r : TransportsCell s i j f) :
    α.hom.hom.app m ≫ (b ≪≫ j.symm).hom = (a ≪≫ i.symm).hom ≫ s.hom.hom.app m := by
  apply (cancel_mono j.hom).mp
  unfold TransportsCell at *
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    r, Iso.inv_hom_id_assoc, l]

end

variable {F G H} {F' : M ⟶ M'} {G' : N ⟶ N'} {H' : P ⟶ P'}

/-- External tensor of two 2-cells on the chosen products. -/
abbrev tensorCell (α : F ⟶ F') (β : G ⟶ G') :=
  tensorMap₂ (M.relativeTensor N) (M'.relativeTensor N') α β

theorem relativeAssociatorNatural_naturality (α : F ⟶ F') (β : G ⟶ G') (γ : H ⟶ H') :
    tensorCell (tensorCell α β) γ ▷ (M'.relativeAssociator N' P').hom ≫
        (relativeAssociatorNatural F' G' H').hom =
      (relativeAssociatorNatural F G H).hom ≫
        (M.relativeAssociator N P).hom ◁ tensorCell α (tensorCell β γ) := by
  apply hom_ext_of_dense (M.triple_dense N P)
  rintro ⟨⟨m,n⟩,p⟩
  have u := TransportsCell.image α m
  have v := TransportsCell.image β n
  have w := TransportsCell.image γ p
  have h := (((u.pair v).pair w).post (Transports.assoc M' N' P' _ _ _)).compare
    ((u.pair (v.pair w)).pre (M.relativeAssociator_pure N P m n p))
  change _ ≫ (relativeAssociatorNatural F' G' H').hom.hom.hom.app _ =
    (relativeAssociatorNatural F G H).hom.hom.hom.app _ ≫ _
  erw [relativeAssociatorNatural_pure, relativeAssociatorNatural_pure]
  exact h

end CatLib.FiniteSemisimpleBimoduleCategory
