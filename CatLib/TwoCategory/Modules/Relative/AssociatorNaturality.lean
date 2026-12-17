/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:54:42 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.TripleDensity
public import CatLib.TwoCategory.Modules.Relative.TransportTensor
public import CatLib.TwoCategory.Modules.Relative.TransportAssociator

/-! # Naturality of the relative product associator

Both routes send a pure tensor to the same right-associated product of
the three images. Check naturality on the three factors and on each
middle balance, then descend the comparison to a bimodule isomorphism.
-/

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

omit [IsAlgClosed k] [CharZero k] in
theorem Transports.image {m n : M.carrier} (f : m ⟶ n) :
    Transports F (Iso.refl _) (Iso.refl _) f (F.obj.toFunctor.map f) :=
  (Category.comp_id _).trans (Category.id_comp _).symm

omit [IsAlgClosed k] [CharZero k] in
theorem TransportsAction.image {K : Type*} [Category* K] [MonoidalCategory K]
    [MonoidalLeftAction K M.carrier] [MonoidalLeftAction K M'.carrier]
    [F.obj.toFunctor.LeftLinear K] (X : K) (m : M.carrier) :
    TransportsAction F X (Iso.refl _) (Iso.refl _) (𝟙 (X ⊙ₗ m)) (μₗ F.obj.toFunctor X m) := by
  unfold TransportsAction
  simp

/-- External tensor of two 1-cells in the chosen bimodule products. -/
abbrev tensorArrow : M.relativeProduct N ⟶ M'.relativeProduct N' :=
  tensorMap (M.relativeTensor N) (M'.relativeTensor N') F G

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

def first (m : M.carrier) (n : N.carrier) (p : P.carrier) :
    ((L) ≫ (A₁)).obj.toFunctor.obj (src m n p) ≅ dst m n p :=
  compPoint (L) (A₁) (tensorPoint (tensorArrow F G) H
    (tensorPoint F G (Iso.refl _) (Iso.refl _)) (Iso.refl _))
    (M'.relativeAssociator_pure N' P' (Fm m) (Gn n) (Hp p))

def second (m : M.carrier) (n : N.carrier) (p : P.carrier) :
    ((A₀) ≫ (R)).obj.toFunctor.obj (src m n p) ≅ dst m n p :=
  compPoint (A₀) (R) (M.relativeAssociator_pure N P m n p)
    (tensorPoint F (tensorArrow G H) (Iso.refl _)
      (tensorPoint G H (Iso.refl _) (Iso.refl _)))

def point (m : M.carrier) (n : N.carrier) (p : P.carrier) :
    ((L) ≫ (A₁)).obj.toFunctor.obj (src m n p) ≅ ((A₀) ≫ (R)).obj.toFunctor.obj (src m n p) :=
  first F G H m n p ≪≫ (second F G H m n p).symm

theorem natural {m m' : M.carrier} {n n' : N.carrier} {p p' : P.carrier}
    (f : m ⟶ m') (g : n ⟶ n') (h : p ⟶ p') :
    let t := (V).tensor.obj.toFunctor.map ((U).tensor.obj.toFunctor.map (f ×ₘ g) ×ₘ h)
    ((L) ≫ (A₁)).obj.toFunctor.map t ≫ (point F G H m' n' p').hom =
      (point F G H m n p).hom ≫ ((A₀) ≫ (R)).obj.toFunctor.map t :=
  ((((Transports.image F f).pair (Transports.image G g)).pair (Transports.image H h)).trans
    (Transports.assoc M' N' P' _ _ _)).compare
      ((Transports.assoc M N P f g h).trans
        ((Transports.image F f).pair ((Transports.image G g).pair (Transports.image H h))))

theorem left (X : A) (m : M.carrier) (n : N.carrier) (p : P.carrier) :
    let t := ((V).outer.leftIso X (M.exterior N m n) p).hom ≫
      ((V).tensor.obj.first p).map ((U).outer.leftIso X m n).hom
    μₗ ((L) ≫ (A₁)).obj.toFunctor X (src m n p) ≫ ((L) ≫ (A₁)).obj.toFunctor.map t ≫
        (point F G H (X ⊙ₗ m) n p).hom =
      X ⊴ₗ (point F G H m n p).hom ≫ μₗ ((A₀) ≫ (R)).obj.toFunctor X (src m n p) ≫
        ((A₀) ≫ (R)).obj.toFunctor.map t := by
  have a := TransportsAction.image F X m
  have l := ((a.pairLeft (G := G) (Iso.refl (Gn n))).pairLeft (G := H) (Iso.refl (Hp p))).trans
    (TransportsAction.assocLeft M' N' P' X (μₗ F.obj.toFunctor X m) (Gn n) (Hp p)) rfl
  have r := (TransportsAction.assocLeft M N P X (𝟙 (X ⊙ₗ m)) n p).trans
    (a.pairLeft (G := tensorArrow G H) (tensorPoint G H (Iso.refl (Gn n)) (Iso.refl (Hp p)))) rfl
  have w := l.compare r
  erw [((U).tensor.obj.first n).map_id (X ⊙ₗ m), Category.comp_id] at w
  exact w

theorem right (X : D) (m : M.carrier) (n : N.carrier) (p : P.carrier) :
    let t := ((V).outer.rightIso (M.exterior N m n) p X).hom
    μₗ ((L) ≫ (A₁)).obj.toFunctor (mop X) (src m n p) ≫ ((L) ≫ (A₁)).obj.toFunctor.map t ≫
        (point F G H m n (p ⊙ᵣ X)).hom =
      (point F G H m n p).hom ⊵ᵣ X ≫ μₗ ((A₀) ≫ (R)).obj.toFunctor (mop X) (src m n p) ≫
        ((A₀) ≫ (R)).obj.toFunctor.map t := by
  have a := TransportsAction.image H (mop X) p
  have l := (TransportsAction.pairRight (F := tensorArrow F G)
    (tensorPoint F G (Iso.refl (Fm m)) (Iso.refl (Gn n))) a).trans
      (TransportsAction.assocRight M' N' P' X (Fm m) (Gn n) (μₗ H.obj.toFunctor (mop X) p)) rfl
  have r := (TransportsAction.assocRight M N P X m n (𝟙 (p ⊙ᵣ X))).trans
    (TransportsAction.pairRight (F := F) (Iso.refl (Fm m))
      (TransportsAction.pairRight (F := G) (Iso.refl (Gn n)) a)) rfl
  have w := l.compare r
  erw [((V).tensor.obj.second (M.exterior N m n)).map_id (p ⊙ᵣ X), Category.comp_id] at w
  exact w

theorem balance₁ (X : B) (m : M.carrier) (n : N.carrier) (p : P.carrier) :
    let t := ((V).tensor.obj.first p).map ((U).tensor.obj.balance m X n).hom
    ((L) ≫ (A₁)).obj.toFunctor.map t ≫ (point F G H m (X ⊙ₗ n) p).hom =
      (point F G H (m ⊙ᵣ X) n p).hom ≫ ((A₀) ≫ (R)).obj.toFunctor.map t := by
  let f := Iso.refl (m ⊙ᵣ X)
  let g := Iso.refl (X ⊙ₗ n)
  let f' := μₗIso F.obj.toFunctor (mop X) m
  let g' := μₗIso G.obj.toFunctor X n
  have l := TransportsAction.image F (mop X) m
  have r := TransportsAction.image G X n
  have a := Transports.balance (f := f) (g := g) (f' := f') (g' := g') l r
  have i := (a.pair (Transports.refl (F := H) (Iso.refl (Hp p)))).trans
    (Transports.assocBalance₁ M' N' P' X f' g' (Hp p))
  have j := (Transports.assocBalance₁ M N P X f g p).trans
    (Transports.balance (f := f) (f' := f')
      (g := (W).outer.leftIso X n p ≪≫ ((W).tensor.obj.first p).mapIso g)
      (g' := (W').outer.leftIso X (Gn n) (Hp p) ≪≫ ((W').tensor.obj.first (Hp p)).mapIso g')
      l (r.pairLeft (G := H) (Iso.refl (Hp p))))
  have w := i.compare j
  have e : (U).tensor.obj.contract X f.inv g.hom = ((U).tensor.obj.balance m X n).hom := by
    rw [BalancedBifunctor.contract_eq]
    simp only [f, g, Iso.refl_inv, Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp]
    erw [Category.comp_id]
  erw [e] at w
  exact w

theorem balance₂ (X : C) (m : M.carrier) (n : N.carrier) (p : P.carrier) :
    let t := ((V).tensor.obj.first p).map ((U).outer.rightIso m n X).inv ≫
      ((V).tensor.obj.balance (M.exterior N m n) X p).hom
    ((L) ≫ (A₁)).obj.toFunctor.map t ≫ (point F G H m n (X ⊙ₗ p)).hom =
      (point F G H m (n ⊙ᵣ X) p).hom ≫ ((A₀) ≫ (R)).obj.toFunctor.map t := by
  let g := Iso.refl (n ⊙ᵣ X)
  let h := Iso.refl (X ⊙ₗ p)
  let g' := μₗIso G.obj.toFunctor (mop X) n
  let h' := μₗIso H.obj.toFunctor X p
  have l := TransportsAction.image G (mop X) n
  have r := TransportsAction.image H X p
  have a := Transports.balance (f := g) (g := h) (f' := g') (g' := h') l r
  have i := (Transports.balance
      (f := (U).outer.rightIso m n X ≪≫ ((U).tensor.obj.second m).mapIso g)
      (f' := (U').outer.rightIso (Fm m) (Gn n) X ≪≫ ((U').tensor.obj.second (Fm m)).mapIso g')
      (g := h) (g' := h')
      (TransportsAction.pairRight (F := F) (Iso.refl (Fm m)) l) r).trans
        (Transports.assocBalance₂ M' N' P' X (Fm m) g' h')
  have j := (Transports.assocBalance₂ M N P X m g h).trans
    ((Transports.refl (F := F) (Iso.refl (Fm m))).pair a)
  have w := i.compare j
  simp only [g, h, Iso.trans_inv, CategoryTheory.Functor.mapIso_inv, Iso.refl_inv, Iso.refl_hom,
    BalancedBifunctor.contract_eq, CategoryTheory.Functor.map_id, Category.id_comp] at w
  erw [Category.comp_id] at w
  exact w

theorem unique :
    ∃! t : (L) ≫ (A₁) ≅ (A₀) ≫ (R), ∀ m n p,
      t.hom.hom.hom.app (src m n p) = (point F G H m n p).hom :=
  existsUnique_iso_of_triples M N P (point F G H) (natural F G H)
    (fun m x n p => balance₁ F G H x m n p) (fun m n x p => balance₂ F G H x m n p)
    (left F G H) (fun m n p x => right F G H x m n p)

end AssociatorNaturality

/-- Naturality isomorphism of the associator in three bimodule functors. -/
def relativeAssociatorNatural :
    tensorArrow (tensorArrow F G) H ≫ (M'.relativeAssociator N' P').hom ≅
      (M.relativeAssociator N P).hom ≫ tensorArrow F (tensorArrow G H) :=
  (AssociatorNaturality.unique F G H).exists.choose

theorem relativeAssociatorNatural_pure (m : M.carrier) (n : N.carrier) (p : P.carrier) :
    (relativeAssociatorNatural F G H).hom.hom.hom.app
      ((M.relativeProduct N).exterior P (M.exterior N m n) p) =
        (AssociatorNaturality.point F G H m n p).hom :=
  (AssociatorNaturality.unique F G H).exists.choose_spec m n p

end CatLib.FiniteSemisimpleBimoduleCategory
