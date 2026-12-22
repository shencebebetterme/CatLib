/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 10:45:50 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Bitransitive.Scalar
public import CatLib.FusionCategory.Pointed.Bitransitive.Detect

/-! # The half-braiding forced by a separating family of returns -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory MonoidalOpposite GradedVec SubgroupDatum
open scoped Classical
universe u
variable {k G Γ : Type u} [Field k] [Group G] [Group Γ]
attribute [local instance] FusionCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
local notation "T" => Untwisted k Γ
local notation "V" => Untwisted k G
local notation "W" => (Untwisted k Γ)ᴹᵒᵖ
local notation "L" => homogeneousLine _ (trivialTwist k G)
local notation "D" => homogeneousLine _ (trivialTwist k Γ)

namespace SubgroupDatum
open MonoidalLeftAction GradedVec.SubgroupAlgebra
open scoped MonoidalLeftAction MonObj
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
variable [Finite Γ] (P : SubgroupDatum (trivialTwist k Γ))
local notation "B" => P.alg.X
local notation "ModP" => RightModules P.alg.X
local notation "m" => RightModules.regular P.alg.X

attribute [local instance] Abelian.hasFiniteBiproducts monoidalOppositeLeftAction
local instance : LinearModuleCategory (Untwisted k Γ) (RightModules P.alg.X) k :=
  RightModules.linearModuleCategory k P.alg.X
local instance : Simple (RightModules.regular P.alg.X) := P.regular_simple


variable [Finite G] {l r : G →* Γ} (comm : ∀ x y, l x * r y = r y * l x)
local notation "A" => axes k l r comm
local notation "F" => Pushforward.twisted l _ (trivialTwist k Γ)
variable {a b : G}

omit [Finite Γ] [Finite G] in
private theorem invertible_flip (e : a*b=b*a) : IsIso (Axes.plain (L a) (L b)) := by
  have p : Interchange.Compatible (L a).obj (L b).obj := by
    intro i j x y nx ny
    have ea : a = i := Classical.byContradiction fun ne => nx ((line_off k ne).elim _ _)
    have eb : b = j := Classical.byContradiction fun ne => ny ((line_off k ne).elim _ _)
    rwa [← ea,← eb]
  let f : L a ⊗ L b ≅ L b ⊗ L a := ObjectProperty.isoMk _ (Interchange.swap p)
  exact f.isIso_hom


theorem restricted_transport (Z : Center (V)) (ha : l a ∈ P.H) (hb : l b ∈ P.H)
    (e : a*b=b*a) (s : letI := (A).leftAction (ModP)
                      SeparatingReturns Z (m)) :
    ActsBy Z e (P.ψ ⟨l a,ha⟩ ⟨l b,hb⟩ / P.ψ ⟨l b,hb⟩ ⟨l a,ha⟩) := by
  let := (A).leftAction (ModP)
  let := (A).leftLinear (ModP)
  let R := actionRight (V) (m)
  let : R.Additive := Functor.additive_of_preserves_binary_products _
  let w := P.ψ ⟨l a,ha⟩ ⟨l b,hb⟩ / P.ψ ⟨l b,hb⟩ ⟨l a,ha⟩
  intro v
  let f : L a ⟶ Z.1 := fromLine v
  let g : L a ⟶ Z.1 := fromLine (centralTransport Z b e v)
  suffices h : g = (w : k) • f by
    have u := congrArg (fromLineLinearEquiv Z.1 a) h
    rw [map_smul] at u
    exact (fromLine_vector _).symm.trans (u.trans (congrArg ((w : k) • ·) (fromLine_vector _)))
  apply sub_eq_zero.mp
  apply detect_line s
  intro t ht
  change R.map (g - (w : k) • f) ≫ t = 0
  rw [R.map_sub,R.map_smul,Preadditive.sub_comp,Linear.smul_comp,sub_eq_zero]
  let h : L b ⊙ₗ m ≅ m := ((P.return_iff ((A).leftLine b)).mpr hb).some
  let := invertible_flip (k := k) e
  let := (isTensorInvertible_of_groupFamily (L) (lineUnitIso _ (trivialTwist k G))
    (GradedVec.lineTensorIso k) b).isEquivalence_actionLeft (ModP)
  apply (actionLeft (ModP) (L b)).map_injective
  apply (cancel_mono h.hom).mp
  let c := Axes.plain (L a) (L b)
  apply (cancel_epi ((αₗ (L a) (L b) (m)).inv ≫ R.map c ≫ (αₗ (L b) (L a) (m)).hom)).mp
  refine (ht.crossing f g c (Axes.crossing Z e v) h.hom).trans (Eq.symm ?_)
  change ((αₗ (L a) (L b) (m)).inv ≫ c ⊵ₗ m ≫ (αₗ (L b) (L a) (m)).hom) ≫ _ = _
  unfold c
  rw [Axes.act_plain l comm (m) e]
  exact P.square_scalar ha hb (by rw [← map_mul,← map_mul,e])
    ((A).leftLine a) ((A).leftLine b) (R.map f ≫ t) h

end SubgroupDatum
end CatLib.TwistedGradedVec
