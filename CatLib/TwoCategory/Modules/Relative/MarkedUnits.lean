/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:03:40 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.MarkedTensor
public import CatLib.TwoCategory.Modules.Relative.Triangle
public import CatLib.TwoCategory.Modules.Relative.LeftTriangle
public import CatLib.TwoCategory.Modules.Relative.RightTriangle
public import CatLib.TwoCategory.Modules.Relative.UnitNaturality

/-! # Unit constraints on marked bimodule categories

Mark the regular bimodule at its tensor unit. The unitors of the
original actions then give the two point comparisons. Compatibility
of the three triangle cells with these comparisons is exactly the
unit axiom of the balancing and the two outer lineators.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory.MarkedFamily
open CategoryTheory MonoidalCategory MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option quotPrecheck false
universe u

/-- The distinguished object of the regular bimodule is the tensor unit. -/
def unit (k : Type u) [Field k] (I : Type*) (A : Type (u+1))
    [Category.{u} A] [FusionCategory k A] : MarkedFamily k I A A :=
  ⟨regular k A, fun _ => 𝟙_ A⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {I : Type*}
    {A B C : Type (u+1)} [Category.{u} A] [Category.{u} B] [Category.{u} C]
    [FusionCategory k A] [FusionCategory k B] [FusionCategory k C]
    {M M' : MarkedFamily k I A B} {N N' : MarkedFamily k I B C}
local infixl:71 " ⊠ " => tensor
local infixr:65 " ⋆ " => Arrow.comp
local infixl:71 " ⊡ " => Arrow.tensor
local notation "ι" => Arrow.id
local notation "α" => Arrow.assoc
local notation "U" => unit k I

/-- Apply the left unit equivalence, then the left action unitor. -/
def Arrow.leftUnit (M : MarkedFamily k I A B) : Arrow ((U) A ⊠ M) M :=
  ⟨M.base.relativeLeftUnitor.hom, fun i =>
    M.base.relativeLeftUnitor_pure (𝟙_ A) (M.pt i) ≪≫ λₗ[A] (M.pt i)⟩

/-- Apply the right unit equivalence, then the right action unitor. -/
def Arrow.rightUnit (M : MarkedFamily k I A B) : Arrow (M ⊠ (U) B) M :=
  ⟨M.base.relativeRightUnitor.hom, fun i =>
    M.base.relativeRightUnitor_pure (M.pt i) (𝟙_ B) ≪≫ ρᵣ[B] (M.pt i)⟩

section
variable {L L' : FiniteSemisimpleBimoduleCategory.{u+1,u} k A B}
    {R R' : FiniteSemisimpleBimoduleCategory.{u+1,u} k B C}
    (F : L ⟶ L') (G : R ⟶ R') {m : L.carrier} {n : R.carrier}
    {m' p : L'.carrier} {n' q : R'.carrier}
    (a : F.obj.toFunctor.obj m ≅ m') (b : G.obj.toFunctor.obj n ≅ n')
local notation "T" => (L'.relativeTensor R').tensor.obj

theorem tensorPoint_first (f : m' ≅ p) :
    (tensorPoint F G (a ≪≫ f) b).hom =
      (tensorPoint F G a b).hom ≫ ((T).first n').map f.hom := by
  change _ ≫ (T).toFunctor.map ((a.hom ≫ f.hom) ×ₘ b.hom) =
    (_ ≫ (T).toFunctor.map (a.hom ×ₘ b.hom)) ≫ (T).toFunctor.map (f.hom ×ₘ 𝟙 n')
  rw [Category.assoc, ← (T).toFunctor.map_comp]
  simp only [prod_comp, Category.comp_id]

theorem tensorPoint_second (g : n' ≅ q) :
    (tensorPoint F G a (b ≪≫ g)).hom =
      (tensorPoint F G a b).hom ≫ ((T).second m').map g.hom := by
  change _ ≫ (T).toFunctor.map (a.hom ×ₘ (b.hom ≫ g.hom)) =
    (_ ≫ (T).toFunctor.map (a.hom ×ₘ b.hom)) ≫ (T).toFunctor.map (𝟙 m' ×ₘ g.hom)
  rw [Category.assoc, ← (T).toFunctor.map_comp]
  simp only [prod_comp, Category.comp_id]

end

local notation "ℓ" => Arrow.leftUnit
local notation "r" => Arrow.rightUnit
namespace Cell

variable (M : MarkedFamily k I A B) (N : MarkedFamily k I B C)

/-- The middle triangle respects the chosen points by the balancing unit law. -/
def triangle :
    Cell (r M ⊡ ι N) (α M ((U) B) N ⋆ ι M ⊡ ℓ N) where
  iso := M.base.relativeTriangle N.base
  comm i := by
    let m := M.pt i
    let n := N.pt i
    let T := (M.base.relativeTensor N.base).tensor.obj
    let a := M.base.triangleShortPoint N.base m (𝟙_ B) n
    let b := M.base.triangleLongPoint N.base m (𝟙_ B) n
    let f := (M.base.relativeTriangle N.base).hom.hom.hom.app
      ((M.base.relativeProduct (regular k B)).exterior N.base
        (M.base.exterior (regular k B) m (𝟙_ B)) n)
    dsimp only [Arrow.comp, Arrow.tensor, Arrow.id, Arrow.leftUnit, Arrow.rightUnit,
      Arrow.assoc, compPoint, Iso.trans_hom, Functor.mapIso_hom]
    rw [tensorPoint_first, tensorPoint_second, ← Category.assoc _ (tensorPoint _ _ _ _).hom]
    change f ≫ b.hom ≫ T.toFunctor.map (𝟙 m ×ₘ (λₗ[B] n).hom) =
      a.hom ≫ T.toFunctor.map ((ρᵣ[B] m).hom ×ₘ 𝟙 n)
    have h : f ≫ b.hom = a.hom ≫ (T.balance m (𝟙_ B) n).hom :=
      M.base.relativeTriangle_pure N.base m (𝟙_ B) n
    rw [← Category.assoc, h, Category.assoc, T.unit]

/-- The left triangle respects the chosen points by the left lineator unit law. -/
def leftTriangle :
    Cell (α ((U) A) M N ⋆ ℓ (M ⊠ N)) (ℓ M ⊡ ι N) where
  iso := M.base.relativeLeftTriangle N.base
  comm i := by
    let m := M.pt i
    let n := N.pt i
    let T := M.base.relativeTensor N.base
    let a := M.base.leftTriangleLongPoint N.base (𝟙_ A) m n
    let b := M.base.leftTriangleShortPoint N.base (𝟙_ A) m n
    let l := T.outer.leftIso (𝟙_ A) m n
    let := T.outer.leftLinear n
    dsimp only [Arrow.comp, Arrow.tensor, Arrow.id, Arrow.leftUnit, Arrow.assoc,
      compPoint, Iso.trans_hom, Functor.mapIso_hom]
    rw [tensorPoint_first]
    erw [relativeLeftTriangle_app]
    change ((a.hom ≫ l.hom) ≫ b.inv) ≫ b.hom ≫ (T.tensor.obj.first n).map (λₗ[A] m).hom =
      _ ≫ _ ≫ (λₗ[A] (M.base.exterior N.base m n)).hom
    rw [Category.assoc, Iso.inv_hom_id_assoc, Category.assoc]
    conv_rhs => rw [← Category.assoc]
    change a.hom ≫ μₗ (T.tensor.obj.first n) (𝟙_ A) m ≫ _ =
      a.hom ≫ (λₗ[A] ((T.tensor.obj.first n).obj m)).hom
    rw [← μₗ_unitality]

/-- The right triangle respects the chosen points by the right lineator unit law. -/
def rightTriangle :
    Cell (r (M ⊠ N)) (α M N ((U) C) ⋆ ι M ⊡ r N) where
  iso := M.base.relativeRightTriangle N.base
  comm i := by
    let m := M.pt i
    let n := N.pt i
    let T := M.base.relativeTensor N.base
    let a := M.base.rightTriangleShortPoint N.base m n (𝟙_ C)
    let b := M.base.rightTriangleLongPoint N.base m n (𝟙_ C)
    let l := T.outer.rightIso m n (𝟙_ C)
    let := T.outer.rightLinear m
    dsimp only [Arrow.comp, Arrow.tensor, Arrow.id, Arrow.rightUnit, Arrow.assoc,
      compPoint, Iso.trans_hom, Functor.mapIso_hom]
    rw [tensorPoint_second, ← Category.assoc _ (tensorPoint _ _ _ _).hom]
    erw [relativeRightTriangle_app]
    change ((a.hom ≫ l.hom) ≫ b.inv) ≫ b.hom ≫ (T.tensor.obj.second m).map (ρᵣ[C] n).hom =
      a.hom ≫ (ρᵣ[C] (M.base.exterior N.base m n)).hom
    rw [Category.assoc, Iso.inv_hom_id_assoc, Category.assoc]
    change a.hom ≫ μᵣ (T.tensor.obj.second m) n (𝟙_ C) ≫ _ =
      a.hom ≫ (ρᵣ[C] ((T.tensor.obj.second m).obj n)).hom
    rw [← μᵣ_unitality]

variable {M N}

section
variable (F : Arrow M M')
local notation "J" => F.map.obj.toFunctor

/-- Naturality of the left unitor carries the distinguished points. -/
def leftUnitNatural :
    Cell (ι ((U) A) ⊡ F ⋆ ℓ M') (ℓ M ⋆ F) where
  iso := relativeLeftUnitorNatural F.map
  comm i := by
    let m := M.pt i
    let n := M'.pt i
    let e := F.pt i
    let T := (regular k A).relativeTensor M.base
    let S := (regular k A).relativeTensor M'.base
    let p := tensorMapSquare T S (𝟙 (regular k A)) F.map
    let L := M'.base.relativeLeftUnitor.hom.obj.toFunctor
    have w := Transports.leftUnitor M'.base (𝟙 (𝟙_ A)) e.hom
    rw [MonoidalLeftAction.id_actionHom] at w
    unfold Transports at w
    change (relativeLeftUnitorNatural F.map).hom.hom.hom.app
          (T.tensor.obj.toFunctor.obj (𝟙_ A,m)) ≫
        (J).map ((M.base.relativeLeftUnitor_pure (𝟙_ A) m).hom ≫ (λₗ[A] m).hom) ≫ e.hom =
      L.map ((p.app (𝟙_ A) m).hom ≫ S.tensor.obj.toFunctor.map (𝟙 (𝟙_ A) ×ₘ e.hom)) ≫
        (M'.base.relativeLeftUnitor_pure (𝟙_ A) n).hom ≫ (λₗ[A] n).hom
    erw [(J).map_comp_assoc, ← δₗ_unitality_hom (J) m (C := A),
      Category.assoc (δₗ J (𝟙_ A) m), relativeLeftUnitorNatural_app_assoc F.map (𝟙_ A) m, L.map_comp_assoc,
      reassoc_of% w, MonoidalLeftAction.actionUnitIso_hom_naturality]

/-- Naturality of the right unitor carries the distinguished points. -/
def rightUnitNatural :
    Cell (F ⊡ ι ((U) B) ⋆ r M') (r M ⋆ F) where
  iso := relativeRightUnitorNatural F.map
  comm i := by
    let m := M.pt i
    let n := M'.pt i
    let e := F.pt i
    let T := M.base.relativeTensor (regular k B)
    let S := M'.base.relativeTensor (regular k B)
    let p := tensorMapSquare T S F.map (𝟙 (regular k B))
    let R := M'.base.relativeRightUnitor.hom.obj.toFunctor
    have w := Transports.rightUnitor M'.base e.hom (𝟙 (𝟙_ B))
    rw [MonoidalRightAction.actionHom_id] at w
    unfold Transports at w
    change (relativeRightUnitorNatural F.map).hom.hom.hom.app
          (T.tensor.obj.toFunctor.obj (m,𝟙_ B)) ≫
        (J).map ((M.base.relativeRightUnitor_pure m (𝟙_ B)).hom ≫ (ρᵣ[B] m).hom) ≫ e.hom =
      R.map ((p.app m (𝟙_ B)).hom ≫ S.tensor.obj.toFunctor.map (e.hom ×ₘ 𝟙 (𝟙_ B))) ≫
        (M'.base.relativeRightUnitor_pure n (𝟙_ B)).hom ≫ (ρᵣ[B] n).hom
    erw [(J).map_comp_assoc, ← δₗ_unitality_hom (J) m (C := Bᴹᵒᵖ),
      Category.assoc (δₗ J (mop (𝟙_ B)) m), relativeRightUnitorNatural_app_assoc F.map m (𝟙_ B), R.map_comp_assoc,
      reassoc_of% w, MonoidalRightAction.actionUnitIso_hom_naturality]

end

end Cell
end CatLib.FiniteSemisimpleBimoduleCategory.MarkedFamily
