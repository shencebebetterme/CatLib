/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:53:54 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralCrossings

/-! # Central triples for braidings on a crossed product

Galindo, *Crossed product tensor categories*, Theorem 5.4. Coherence is
tested with the two hexagons on homogeneous objects, with no choice of
strictification.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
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

variable [IsMulCommutative G] (r : P.Central)

/-- Extract the two natural automorphisms and the interchange of factors. -/
def decode (b : BraidedCategory C) : P.Tables where
  lower := P.theta r (@central _ _ _ _ _ _ _ _ _ _ P (reverseBraiding C))
  upper := P.theta r P.central
  exchange g h := (P.exchangeIso g h).symm
    (@BraidedCategory.braiding _ _ _ (γ.homogeneousBraiding b)
      (P.factors.second g) (P.factors.second h))

theorem decode_spec (b : BraidedCategory C) :
    P.encode r (P.decode r b) = P.factors.extract (γ.homogeneousBraiding b) := by
  apply TensorFactors.Triple.ext
  · funext V g
    apply Iso.ext
    apply (J).map_injective
    let e := P.theta_spec r (@central _ _ _ _ _ _ _ _ _ _ P (reverseBraiding C)) g V
    let f := γ.homogeneousBraiding_apply b (P.factors.first V) (P.factors.second g)
    exact (congrArg Iso.inv e).trans (congrArg Iso.hom f).symm
  · funext g V
    apply Iso.ext
    apply (J).map_injective
    let e := P.theta_spec r P.central g V
    let f := γ.homogeneousBraiding_apply b (P.factors.second g) (P.factors.first V)
    exact (congrArg Iso.hom e).trans (congrArg Iso.hom f).symm
  · funext g h
    exact (P.exchangeIso g h).apply_symm_apply _

def Tables.Coherent (c : BraidedCategory (D)) (t : P.Tables) : Prop :=
  (P.encode r t).Valid (P.neutral c)

/-- A braiding extending the neutral braiding is uniquely specified by two
families in Aut⊗(Id) and coherent exchanges U(g,h) ≅ U(h,g). -/
def centralClassification (c : BraidedCategory (D)) :
    {b : BraidedCategory C // γ.ExtendsNeutral c b} ≃
      {t : P.Tables // Tables.Coherent P r c t} where
  toFun b := ⟨P.decode r b.val, by
    unfold Tables.Coherent
    rw [P.decode_spec]
    exact (P.braidingClassification c b).property⟩
  invFun t := (P.braidingClassification c).symm ⟨P.encode r t.val,t.property⟩
  left_inv b := by
    apply (P.braidingClassification c).injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (P.decode_spec r b.val)
  right_inv t := by
    apply Subtype.ext
    apply P.encode_injective r
    rw [P.decode_spec]
    exact congrArg Subtype.val
      ((P.braidingClassification c).apply_symm_apply ⟨P.encode r t.val,t.property⟩)

end Frame
end CatLib.FusionGrading
