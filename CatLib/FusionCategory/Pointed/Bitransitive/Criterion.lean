/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 10:12:45 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Bitransitive.Translations
public import CatLib.TensorCategory.Center.InverseCriterion

/-! # Invertibility of a bimodule defined by commuting coordinate subgroups -/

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
variable [Finite G] {l r : G →* Γ} (A : Axes k l r)

open Bitransitive
variable [CharZero k] [IsAlgClosed k]
local instance : FiniteAbelianCategory k (RightModules P.alg.X) :=
  RightModules.finiteAbelian k P.alg

theorem dual_iff_admissible [l.range.Normal] [r.range.Normal]
    (il : Function.Injective l) (ir : Function.Injective r)
    (comm : ∀ x y, l x * r y = r y * l x) :
    letI := A.leftAction (ModP)
    letI := A.rightAction (ModP)
    letI := A.leftLinear (ModP)
    letI := A.rightLinear (ModP)
    ((A.bimodule (ModP)).dualTranslations k).IsEquivalence ↔
      Bitransitive.Admissible P.H P.ψ r.range l.range := by
  let := A.leftAction (ModP)
  let := A.rightAction (ModP)
  let := A.bimodule (ModP)
  let := A.leftLinear (ModP)
  let := A.rightLinear (ModP)
  have s := semisimple_indecomposable (trivialTwist k Γ) P.H P.ψ P.law
  have e : Nat.card r.range = Nat.card l.range :=
    (Nat.card_congr (MonoidHom.ofInjective ir).toEquiv).symm.trans
      (Nat.card_congr (MonoidHom.ofInjective il).toEquiv)
  have c : ∀ {x y}, x ∈ r.range → y ∈ l.range → x*y=y*x := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact (comm _ _).symm
  rw [translation_kernel_iff (k := k) s.1 (m),P.left_transitive_iff A,
    Bitransitive.admissible_iff P.H r.range l.range c P.ψ P.law e]
  refine and_congr_right fun tr => ?_
  simp_rw [P.translation_trivial_iff A tr comm]
  constructor
  · rintro h ⟨a,⟨y,rfl⟩,hy⟩ t
    have eq := h y⁻¹ (by
      rw [inv_inv]
      exact ⟨hy,fun x hx => div_eq_one.mp (t ⟨l x,⟨x,rfl⟩,hx⟩)⟩)
    apply Subtype.ext
    change r y = 1
    rw [inv_eq_one.mp eq,map_one]
  · rintro h y ⟨hy,t⟩
    have eq := h ⟨r y⁻¹,⟨y⁻¹,rfl⟩,hy⟩ (by
      rintro ⟨_,⟨x,rfl⟩,hx⟩
      exact div_eq_one.mpr (t x hx))
    exact inv_eq_one.mp (ir ((congrArg Subtype.val eq).trans (map_one r).symm))

end SubgroupDatum
end CatLib.TwistedGradedVec
