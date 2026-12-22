/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 10:50:48 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Bitransitive.Preimage
public import CatLib.FusionCategory.Pointed.Bitransitive.ImageSupport

/-! # The image in (12) has flux in the second stabilizer -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.TwoFactors
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter GradedVec SubgroupDatum
open MonoidalLeftAction BraidedAutEquivClass
open scoped Classical MonoidalLeftAction
attribute [local instance] FusionCategory.reverseTensor monoidalOppositeLeftAction
  Abelian.hasFiniteBiproducts centerRigid fusionCategory_center FusionCategory.center braidedFusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
variable {k G : Type} [Field k] [Group G] [Fintype G] [IsAlgClosed k] [CharZero k]
local instance : Finite Gᵐᵒᵖ := Finite.of_injective MulOpposite.unop MulOpposite.unop_injective
variable (P : SubgroupDatum (trivialTwist k (G × Gᵐᵒᵖ)))
  (h : Bitransitive.Admissible P.H P.ψ (left G).range (right G).range)
local notation "V" => Untwisted k G
local notation "T" => Untwisted k (G × Gᵐᵒᵖ)
local notation "A" => standard k G
local notation "ModP" => RightModules P.alg.X
local notation "m" => RightModules.regular P.alg.X
local notation "h₀" => trivialTwist k G
local notation "S₀" => Subtype.val (canonicalCopy (𝕜 := k) G)
local notation "Triples" => DoubleTriple (fun _ _ _ : G => (1 : kˣ))

open scoped MonoidalRightAction
local notation "L" => homogeneousLine _ (trivialTwist k G)
local instance : Simple (RightModules.regular P.alg.X) := P.regular_simple

theorem image_flux (Z : Center (V)) (hz : (S₀).property Z) {a : G}
    (ha : HasFlux ((model P h).transport.equiv.functor.obj Z) a) :
    right G a⁻¹ ∈ P.H := by
  let W := (model P h).transport.equiv.functor.obj Z
  have : Nontrivial (L a ⟶ W.1) := (fromLineEquiv W.1 a).nontrivial_congr.mpr ha
  obtain ⟨i,ni⟩ := exists_ne (0 : L a ⟶ W.1)
  let : Simple (L a) := GradedVec.simple_line k a
  let J := model P h
  let v : J.carrier := (m)
  let : Simple v := P.regular_simple
  let : Simple (v ⊙ᵣ L a) := by
    let X := homogeneousLine _ (trivialTwist k (G × Gᵐᵒᵖ)) (right G a⁻¹)
    let := (isTensorInvertible_of_groupFamily (homogeneousLine _ (trivialTwist k (G × Gᵐᵒᵖ)))
      (lineUnitIso _ _) (GradedVec.lineTensorIso k) (right G a⁻¹)).isEquivalence_actionLeft (ModP)
    let : Simple ((actionRight (T) (m)).obj X) := simple_obj (actionLeft (ModP) X) (m)
    exact Simple.of_iso ((actionRight (T) (m)).mapIso ((A).rightLine a))
  exact (P.return_iff ((A).rightLine a)).mp (J.right_stabilizer Z v (canonical_sum _ hz) (L a) i ni)

/-- The support of the image of Rep(G) can be read on the regular
object for its triple. -/
theorem image_bound (Q : Triples)
    (eq : (show BraidedAutEquivClass k (Center (V)) from of (model P h).transport) • S₀ =
      Q.subcategory (h₀)) (a : G) (ha : a ∈ Q.K) : right G a⁻¹ ∈ P.H := by
  let n := trivial_normalized (𝕜 := k) G
  let E : LinearBraidedEquivalence k (Center (V)) (Center (V)) := (model P h).transport
  let W := Q.regularObject (h₀) n
  let Z := E.equiv.inverse.obj W
  let i : E.equiv.functor.obj Z ≅ W := E.equiv.counitIso.app W
  have w : (Q.subcategory (h₀)).property W := by
    rw [Q.subcategory_property (h₀) n]
    exact Q.regular_mem (h₀) n
  have z := ((smul_eq_iff E _ _).mp eq Z).mpr ((Q.subcategory (h₀)).property.prop_of_iso i.symm w)
  apply image_flux P h Z z
  let : Nontrivial ((eval k a).obj ((Center.forget (V)).obj W)) :=
    (Q.regular_support (h₀) n a).mpr ha
  exact ((eval k a).mapIso ((Center.forget (V)).mapIso i.symm)).toLinearEquiv.injective.nontrivial

end CatLib.TwistedGradedVec.TwoFactors
