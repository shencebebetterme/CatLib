/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 10:09:39 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Bitransitive.Actions
public import CatLib.FusionCategory.Pointed.Bitransitive.Stabilizer
public import CatLib.FusionCategory.Pointed.SubgroupModules
public import CatLib.GroupTheory.Bitransitive

/-! # Transitivity of the left action on a graded bimodule -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory MonoidalOpposite GradedVec SubgroupDatum
open scoped Classical
universe u
variable {k G H Γ : Type u} [Field k] [Group G] [Group H] [Group Γ]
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
variable [Finite G] {l : G →* Γ} {r : H →* Γ} (A : Axes k l r)

theorem return_iff {a : Γ} {X : T} (e : X ≅ D a) :
    Nonempty (X ⊙ₗ m ≅ m) ↔ a ∈ P.H := by
  let := simpleAction _ (trivialTwist k Γ) (ModP)
  let i := SimpleClass.of (m)
  let u : (a • i).rep ≅ X ⊙ₗ m :=
    simpleActionRep _ (trivialTwist k Γ) _ a i ≪≫
    (actionLeft (ModP) (D a)).mapIso (SimpleClass.repOfIso (m)) ≪≫
    (actionRight (T) (m)).mapIso e.symm
  rw [← stabilizer_regular (trivialTwist k Γ) P.H P.ψ P.law]
  change _ ↔ a • i = i
  constructor
  · rintro ⟨f⟩
    simpa [i] using SimpleClass.of_eq_iff.mpr ⟨u ≪≫ f⟩
  intro h
  exact ⟨u.symm ≪≫ eqToIso (congrArg SimpleClass.rep h) ≪≫ SimpleClass.repOfIso (m)⟩

theorem left_transitive_iff [l.range.Normal] :
    letI := A.leftAction (ModP)
    IsIndecomposableSemisimpleAction (C := V) (M := ModP) ↔ l.range ⊔ P.H = ⊤ := by
  let := A.leftAction (ModP)
  let := A.leftLinear (ModP)
  let := simpleAction _ (trivialTwist k Γ) (ModP)
  let i := SimpleClass.of (m)
  have st : MulAction.stabilizer Γ i = P.H :=
    stabilizer_regular (trivialTwist k Γ) P.H P.ψ P.law
  have s := semisimple_indecomposable (trivialTwist k Γ) P.H P.ψ P.law
  let (n : ModP) : (actionRight (T) n).Additive := Functor.additive_of_preserves_binary_products _
  let u (x : G) : (l x • i).rep ≅ L x ⊙ₗ m :=
    simpleActionRep _ (trivialTwist k Γ) _ _ i ≪≫
    (actionLeft (ModP) (D (l x))).mapIso (SimpleClass.repOfIso (m)) ≪≫
    (actionRight (T) (m)).mapIso (A.leftLine x).symm
  rw [line_orbit_iff (k := k) (G := G) s.1 (m)]
  constructor
  · intro orbit
    apply top_unique
    intro a _
    obtain ⟨x,⟨f⟩⟩ := orbit (a • i)
    have e : l x • i = a • i := by simpa using SimpleClass.of_eq_iff.mpr ⟨u x ≪≫ f⟩
    refine Subgroup.mem_sup_of_normal_left.mpr ⟨l x,⟨x,rfl⟩,(l x)⁻¹*a,?_,mul_inv_cancel_left _ _⟩
    rw [← st,MulAction.mem_stabilizer_iff,mul_smul,← e,inv_smul_smul]
  intro full j
  obtain ⟨a,rfl⟩ := ((indecomposable_iff_pretransitive _ (trivialTwist k Γ) (ModP) s.1).mp s.2).exists_smul_eq i j
  obtain ⟨_,⟨x,rfl⟩,b,hb,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp
    (show a ∈ l.range ⊔ P.H from full.symm ▸ Subgroup.mem_top a)
  rw [← st,MulAction.mem_stabilizer_iff] at hb
  rw [mul_smul,hb]
  exact ⟨x,⟨(u x).symm⟩⟩

end SubgroupDatum
end CatLib.TwistedGradedVec
