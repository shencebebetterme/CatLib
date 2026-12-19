/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:45:02 +08:00
-/
module

public import CatLib.FusionCategory.Grading.NeutralGeneratorCrossing
public import CatLib.FusionCategory.Grading.CentralLineHexagons

/-! # Lifting exchanges of central factors to the relative center -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {G : Type u} [Group G] (γ : FusionGrading k C G)
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] neutralFusionCategory
set_option maxHeartbeats 1200000
local notation "D" => γ.Component 1
variable {γ}
namespace Frame
variable (P : γ.Frame)
local notation "J" => γ.homogeneousInclusion
local notation "I" => ObjectProperty.ι (γ.component k C 1)

open RelativeHalfBraiding CrossingSquare
local notation "H" => γ.Homogeneous
variable (r : P.Central)
local notation "R" => RelativeCenter (I)
local notation "U" => RelativeCenter.forget (I)
open Category
set_option backward.isDefEq.respectTransparency false

variable [IsMulCommutative G]
namespace CenterTables
variable {P r} (s : P.CenterTables r)

def liftExchange (g h : G) : P.relativeFactor r g h ≅ P.relativeFactor r h g :=
  RelativeCenter.isoMk ((I).mapIso (s.tables.exchange g h)) fun V =>
    congrArg (fun f => f.hom) ((s.exchange g h).hom.comm V)

def liftPair (g h : G) : P.relativeLine r g ⊗ P.relativeLine r h ≅
    P.relativeLine r h ⊗ P.relativeLine r g :=
  (P.relativeFactorIso r g h).symm ≪≫
    whiskerRightIso (s.liftExchange g h) (P.relativeLine r (g*h)) ≪≫ P.swapLine r g h

def pair (g h : G) : P.X g ⊗ P.X h ≅ P.X h ⊗ P.X g :=
  (U).mapIso (s.liftPair g h)

theorem pair_spec {g h m : G} (p : g*h = m) (p' : h*g = m) :
    (P.pairAt p).hom ≫ (s.pair g h).hom =
      (s.exchange g h).hom.f.hom ▷ P.X m ≫ (P.pairAt p').hom := by
  subst m
  have l : P.pairAt (rfl : g*h = g*h) = P.factorIso g h := by
    apply Iso.ext
    simp [pairAt]
  have w : P.pairAt p' = (U).mapIso (P.swapLine r g h) := (P.forget_swapLine r g h).symm
  rw [l,w,← P.forget_relativeFactorIso r g h]
  change ((U).mapIso (P.relativeFactorIso r g h)).hom ≫
    ((U).mapIso (P.relativeFactorIso r g h)).inv ≫ _ = _
  rw [Iso.hom_inv_id_assoc]
  rfl

theorem pair_encoded (g h : G) :
    (J).mapIso (P.exchangeIso g h (s.tables.exchange g h)) = s.pair g h := by
  unfold exchangeIso
  rw [Equiv.trans_apply]
  refine Eq.trans ((Functor.FullyFaithful.ofFullyFaithful (J)).isoEquiv.apply_symm_apply _) ?_
  apply Iso.ext
  have w := s.pair_spec (rfl : g*h = g*h) (mul_comm' h g)
  have l : P.pairAt (rfl : g*h = g*h) = P.factorIso g h := by
    apply Iso.ext
    simp [pairAt]
  rw [l] at w
  change (P.factorIso g h).inv ≫ (s.exchange g h).hom.f.hom ▷ P.X (g*h) ≫
    (P.pairAt (mul_comm' h g)).hom = _
  rw [← w,Iso.inv_hom_id_assoc]

end CenterTables

variable (g : G) (t : TensorIdentityAut (γ.Component 1))
    (L : ∀ h, P.relativeLine r g ⊗ P.relativeLine r h ≅ P.relativeLine r h ⊗ P.relativeLine r g)

omit [IsMulCommutative G] in
theorem line_swap (V : D) (h : G) :
    CrossingSquare (crossTests (((r g).twist t).β V) ((U).mapIso (L h)))
      (crossTests ((U).mapIso (L h)) (((r g).twist t).β V)) ((r h).β V).inv := by
  apply CrossingSquare.symm (e := (r h).β V)
  rw [interchange]
  exact intertwine_change V _ _ _ _ (L h).hom.f ((L h).hom.comm V)
    ((r g).twist_hom t V) (unchanged (r h) V) (unchanged (r h) V)
    ((r g).twist_hom t V) (by rw [id_comp,comp_id])

def lineGenerator
    (d : ∀ h l, CrossingSquare (crossTests (((r g).twist t).β (P.factor h l))
      ((U).mapIso (L (h*l)))) (crossTests ((U).mapIso (L h)) ((U).mapIso (L l)))
        (P.factorIso h l).hom) : P.GeneratorCrossing (P.X g) where
  neutral := (r g).twist t
  line h := (U).mapIso (L h)
  move V h := ((r h).β V).symm
  swap V h := P.line_swap r g t L V h
  product := d

end Frame

end CatLib.FusionGrading
