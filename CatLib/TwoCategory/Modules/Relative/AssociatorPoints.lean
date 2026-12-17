/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:58:55 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.AssociatorNaturality

/-! # Naturality of the associator at arbitrary chosen images of pure points -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxLeftLinear Functor.LeftLinear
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

variable {m : M.carrier} {n : N.carrier} {p : P.carrier}
    {m' : M'.carrier} {n' : N'.carrier} {p' : P'.carrier}
    (a : F.obj.toFunctor.obj m ≅ m') (b : G.obj.toFunctor.obj n ≅ n')
    (c : H.obj.toFunctor.obj p ≅ p')

/-- Changing the two points amounts to tensoring their changes. -/
theorem tensorPoint_post {i : M'.carrier} {j : N'.carrier} (f : m' ≅ i) (g : n' ≅ j) :
    (tensorPoint F G (a ≪≫ f) (b ≪≫ g)).hom =
      (tensorPoint F G a b).hom ≫ (M'.relativeTensor N').tensor.obj.toFunctor.map (f.hom ×ₘ g.hom) := by
  let T := (M'.relativeTensor N').tensor.obj.toFunctor
  let e := tensorMapSquare (M.relativeTensor N) (M'.relativeTensor N') F G
  change (e.app m n).hom ≫ T.map ((a.hom ≫ f.hom) ×ₘ (b.hom ≫ g.hom)) =
    ((e.app m n).hom ≫ T.map (a.hom ×ₘ b.hom)) ≫ _
  rw [Category.assoc, ← T.map_comp]
  rfl

theorem tensorPoint_refl :
    (tensorPoint F G (Iso.refl (F.obj.toFunctor.obj m)) (Iso.refl (G.obj.toFunctor.obj n))).hom =
      ((tensorMapSquare (M.relativeTensor N) (M'.relativeTensor N') F G).app m n).hom := by
  change _ ≫ (M'.relativeTensor N').tensor.obj.toFunctor.map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

namespace AssociatorNaturality
local notation "U" => M.relativeTensor N
local notation "V" => (M.relativeProduct N).relativeTensor P
local notation "W" => N.relativeTensor P
local notation "S" => M.relativeTensor (N.relativeProduct P)
local notation "U'" => M'.relativeTensor N'
local notation "W'" => N'.relativeTensor P'
local notation "Fm" m:max => F.obj.toFunctor.obj m
local notation "Gn" n:max => G.obj.toFunctor.obj n
local notation "Hp" p:max => H.obj.toFunctor.obj p
local notation "A₀" => (M.relativeAssociator N P).hom
local notation "A₁" => (M'.relativeAssociator N' P').hom
local notation "L" => tensorArrow (tensorArrow F G) H
local notation "R" => tensorArrow F (tensorArrow G H)
local notation "src" m:max n:max p:max => (M.relativeProduct N).exterior P (M.exterior N m n) p
local notation "dst" m:max n:max p:max => M'.exterior (N'.relativeProduct P') (Fm m)
    (N'.exterior P' (Gn n) (Hp p))


local notation "V'" => (M'.relativeProduct N').relativeTensor P'
local notation "S'" => M'.relativeTensor (N'.relativeProduct P')

theorem first_post :
    (compPoint (L) (A₁) (tensorPoint (tensorArrow F G) H (tensorPoint F G a b) c)
      (M'.relativeAssociator_pure N' P' m' n' p')).hom =
      (first F G H m n p).hom ≫ (S').tensor.obj.toFunctor.map
        (a.hom ×ₘ (W').tensor.obj.toFunctor.map (b.hom ×ₘ c.hom)) := by
  have w := Transports.assoc M' N' P' a.hom b.hom c.hom
  unfold Transports at w
  let D₀ := (U').tensor.obj.toFunctor.mapIso (a.prod b)
  have i := tensorPoint_post (tensorArrow F G) H
    (tensorPoint F G (Iso.refl (Fm m)) (Iso.refl (Gn n))) (Iso.refl (Hp p)) D₀ c
  have h : (tensorPoint F G (Iso.refl (Fm m)) (Iso.refl (Gn n))) ≪≫ D₀ =
      tensorPoint F G a b := Iso.ext (by rw [Iso.trans_hom, tensorPoint_refl]; rfl)
  rw [h, Iso.refl_trans] at i
  unfold first compPoint
  simp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom]
  erw [i, CategoryTheory.Functor.map_comp, Category.assoc, w, Category.assoc]

theorem second_post :
    (compPoint (A₀) (R) (M.relativeAssociator_pure N P m n p)
      (tensorPoint F (tensorArrow G H) a (tensorPoint G H b c))).hom =
      (second F G H m n p).hom ≫ (S').tensor.obj.toFunctor.map
        (a.hom ×ₘ (W').tensor.obj.toFunctor.map (b.hom ×ₘ c.hom)) := by
  let D₀ := (W').tensor.obj.toFunctor.mapIso (b.prod c)
  have i := tensorPoint_post F (tensorArrow G H) (Iso.refl (Fm m))
    (tensorPoint G H (Iso.refl (Gn n)) (Iso.refl (Hp p))) a D₀
  have h : (tensorPoint G H (Iso.refl (Gn n)) (Iso.refl (Hp p))) ≪≫ D₀ =
      tensorPoint G H b c := Iso.ext (by rw [Iso.trans_hom, tensorPoint_refl]; rfl)
  rw [h, Iso.refl_trans] at i
  unfold second compPoint
  simp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom]
  rw [i]
  exact (Category.assoc _ _ _).symm

/-- The associator's naturality square commutes with any choices of
identifications of the three images. -/
theorem comm :
    (relativeAssociatorNatural F G H).hom.hom.hom.app (src m n p) ≫
      (compPoint (A₀) (R) (M.relativeAssociator_pure N P m n p)
        (tensorPoint F (tensorArrow G H) a (tensorPoint G H b c))).hom =
      (compPoint (L) (A₁) (tensorPoint (tensorArrow F G) H (tensorPoint F G a b) c)
        (M'.relativeAssociator_pure N' P' m' n' p')).hom := by
  rw [first_post, second_post, relativeAssociatorNatural_pure, point,
    Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]

end AssociatorNaturality
end CatLib.FiniteSemisimpleBimoduleCategory
