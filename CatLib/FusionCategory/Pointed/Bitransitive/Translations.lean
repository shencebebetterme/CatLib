/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 10:12:10 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Bitransitive.Cosets
public import CatLib.FusionCategory.Pointed.Bitransitive.Square

/-! # The cocycle test for a trivial translation -/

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

variable [Finite H]
local notation "Y" => homogeneousLine _ (trivialTwist k H)

/-- Nikshych–Riepel, Lemma 5.1. Only the left transitivity condition is
needed. A right translation by degree y acts in the ambient category by
the line supported at r(y⁻¹). -/
theorem translation_trivial_iff [l.range.Normal] (tr : l.range ⊔ P.H = ⊤)
    (comm : ∀ x y, l x * r y = r y * l x) (y : H) :
    letI := A.leftAction (ModP)
    letI := A.rightAction (ModP)
    Nonempty ((A.bimodule (ModP)).rightTranslations.obj (Y y) ≅ ModuleFunctor.id (V) (ModP)) ↔
      ∃ hy : r y⁻¹ ∈ P.H, ∀ x (hx : l x ∈ P.H),
        P.ψ ⟨r y⁻¹,hy⟩ ⟨l x,hx⟩ = P.ψ ⟨l x,hx⟩ ⟨r y⁻¹,hy⟩ := by
  let := A.leftAction (ModP)
  let := A.rightAction (ModP)
  let := A.bimodule (ModP)
  let := A.leftLinear (ModP)
  let := A.rightLinear (ModP)
  have s := semisimple_indecomposable (trivialTwist k Γ) P.H P.ψ P.law
  rw [translation_line_iff (k := k) s.1 (m) ((P.left_transitive_iff A).mpr tr) y]
  constructor
  · rintro ⟨g,h⟩
    have hy := (P.return_iff (A.rightLine y)).mp ⟨g⟩
    refine ⟨hy,fun x hx => ?_⟩
    obtain ⟨f⟩ := (P.return_iff (A.leftLine x)).mpr hx
    exact ((P.square_iff hx hy (comm x y⁻¹) (A.leftLine x) (A.rightLine y)
      (A.compatible (mop (L x)) (Y y)) f g).mp (h x f)).symm
  · rintro ⟨hy,h⟩
    obtain ⟨g⟩ := (P.return_iff (A.rightLine y)).mpr hy
    refine ⟨g,fun x f => ?_⟩
    have hx := (P.return_iff (A.leftLine x)).mp ⟨f⟩
    exact (P.square_iff hx hy (comm x y⁻¹) (A.leftLine x) (A.rightLine y)
      (A.compatible (mop (L x)) (Y y)) f g).mpr (h x hx).symm

end SubgroupDatum
end CatLib.TwistedGradedVec
