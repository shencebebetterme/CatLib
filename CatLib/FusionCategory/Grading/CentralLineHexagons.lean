/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:34:09 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralBlockSwap

/-! # Both three-generator hexagons in the neutral component -/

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

variable (r : P.Central)

set_option backward.isDefEq.respectTransparency false

open FactorTrees BraidedCategory
variable [IsMulCommutative G]

/-- Galindo (5.5). From (gh)l to l(gh), by way of g(lh) and (lg)h.
The lower family in our tables records the inverse crossing. -/
def CenterTables.LeftHexagon (s : P.CenterTables r) : Prop :=
  ∀ {g h l m n o a : G} (p : g*h = m) (q : h*l = n) (q' : l*h = n)
    (w : g*l = o) (w' : l*g = o) (e : m*l = a) (e' : l*m = a) (f : g*n = a) (d : o*h = a),
    (((s.lower l)⁻¹).app (P.factor g h) ⊗ₘ (s.exchange m l).hom.f) =
      (P.centralOmega r p q e f).inv.f ≫ (s.exchange h l).hom.f ▷ P.factor g n ≫
      (P.centralOmega r w q' d f).hom.f ≫ (s.exchange g l).hom.f ▷ P.factor o h ≫
      (P.centralOmega r w' p d e').inv.f

/-- Galindo (5.6). From g(hl) to (hl)g, by way of (hg)l and h(lg). -/
def CenterTables.RightHexagon (s : P.CenterTables r) : Prop :=
  ∀ {g h l m n o a : G} (p : g*h = m) (p' : h*g = m) (q : h*l = n)
    (w : g*l = o) (w' : l*g = o) (e : m*l = a) (f : g*n = a) (f' : n*g = a) (d : h*o = a),
    ((s.upper g).app (P.factor h l) ⊗ₘ (s.exchange g n).hom.f) =
      (P.centralOmega r p q e f).hom.f ≫ (s.exchange g h).hom.f ▷ P.factor m l ≫
      (P.centralOmega r p' w e d).inv.f ≫ (s.exchange g l).hom.f ▷ P.factor h o ≫
      (P.centralOmega r q w' f' d).hom.f

variable (b : BraidedCategory C)

theorem decodeCenter_left : CenterTables.LeftHexagon P r (P.decodeCenter r b) := by
  intro g h l m n o a p q q' w w' e e' f d
  let := (P.inv a).isEquivalence_tensorRight
  apply (γ.component k C 1).hom_ext
  exact descend (P.leftTree p e) (P.rightTree r q f) (P.rightTree r q' f)
    (P.leftTree w d) (P.leftTree w' d) (P.rightTree r p e')
    (braiding_tensor_left_hom (P.X g) (P.X h) (P.X l))
    (P.centralOmega_inv r p q e f) (P.rightTree_swap r b q q' f)
    (P.centralOmega_spec r w q' d f) (P.leftTree_swap r b w w' d)
    (P.centralOmega_inv r w' p d e') (P.leftTree_block r b p e e')

theorem decodeCenter_right : CenterTables.RightHexagon P r (P.decodeCenter r b) := by
  intro g h l m n o a p p' q w w' e f f' d
  let := (P.inv a).isEquivalence_tensorRight
  apply (γ.component k C 1).hom_ext
  exact descend (P.rightTree r q f) (P.leftTree p e) (P.leftTree p' e)
    (P.rightTree r w d) (P.rightTree r w' d) (P.leftTree q f')
    (braiding_tensor_right_hom (P.X g) (P.X h) (P.X l))
    (P.centralOmega_spec r p q e f) (P.leftTree_swap r b p p' e)
    (P.centralOmega_inv r p' w e d) (P.rightTree_swap r b w w' d)
    (P.centralOmega_spec r q w' f' d) (P.rightTree_block r b q f f')

theorem CenterTables.Coherent.hexagons {c : BraidedCategory (D)} {s : P.CenterTables r}
    (h : s.Coherent c) : CenterTables.LeftHexagon P r s ∧ CenterTables.RightHexagon P r s := by
  obtain ⟨v,e⟩ := (P.centerClassification r c).surjective ⟨s,h⟩
  have eq : P.decodeCenter r v.val = s := congrArg Subtype.val e
  rw [← eq]
  exact ⟨P.decodeCenter_left r v.val,P.decodeCenter_right r v.val⟩

end Frame

end CatLib.FusionGrading
