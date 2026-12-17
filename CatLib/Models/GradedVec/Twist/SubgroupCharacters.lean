/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:53:44 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.SubgroupAlgebraIso

/-! # Characters of a twisted subgroup algebra

All graded algebra endomorphisms are diagonal automorphisms. Their
eigenvalues form an ordinary character, independently of the cochain.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec.SubgroupAlgebra
open CategoryTheory MonoidalCategory
open scoped Classical MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u
variable {k G : Type u} [Field k] [Group G] (H : Subgroup G) (finite : (H : Set G).Finite)
  {ω : G → G → G → kˣ} (hω : IsAssociatorCocycle ω)
  (ψ : H → H → kˣ) (hψ : IsSubgroupAlgebraCochain ω H ψ)
local notation "A" => algebra H finite ψ hψ hω
local notation "V" => ObjectProperty.FullSubcategory.obj (supportedLines k (H : Set G) finite)
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear

/-- Scale each homogeneous line by the value of the character. -/
def characterEnd (χ : H →* kˣ) : A ⟶ A :=
  (isoOfRescaling H finite hω ψ ψ hψ hψ χ (fun a b => by rw [map_mul,mul_comm])).hom

theorem lineScalar_characterEnd (χ : H →* kˣ) (a : H) :
    lineScalar H finite (characterEnd H finite hω ψ hψ χ).hom.hom a = χ a := by
  change ((if h : a.val ∈ H then χ ⟨a.val,h⟩ else 1 : kˣ) : k) * (1 : k) = _
  rw [dite_eq_left a.property,mul_one]

theorem end_ext {f g : A ⟶ A}
    (h : ∀ a, lineScalar H finite f.hom.hom a = lineScalar H finite g.hom.hom a) : f = g := by
  apply Mon.Hom.ext
  apply ObjectProperty.hom_ext (IsFinite k G)
  apply NatTrans.ext
  funext ⟨x⟩
  apply ModuleCat.hom_ext
  ext v
  funext p
  let a : H := ⟨x,p.down⟩
  exact (apply_lineScalar H finite f.hom.hom a v).trans
    ((congrArg (· * v p) (h a)).trans (apply_lineScalar H finite g.hom.hom a v).symm)

theorem characterEnd_comp (χ τ : H →* kˣ) :
    characterEnd H finite hω ψ hψ (χ*τ) =
      characterEnd H finite hω ψ hψ χ ≫ characterEnd H finite hω ψ hψ τ := by
  apply end_ext
  intro a
  let f := (characterEnd H finite hω ψ hψ χ).hom.hom
  let g := (characterEnd H finite hω ψ hψ τ).hom.hom
  rw [lineScalar_characterEnd]
  change (χ a : k) * τ a = g.app ⟨a.val⟩ (f.app ⟨a.val⟩ (basisVector H finite a)) ⟨a.property⟩
  erw [apply_lineScalar H finite g a]
  change _ = lineScalar H finite g a * lineScalar H finite f a
  unfold f g
  rw [lineScalar_characterEnd,lineScalar_characterEnd,mul_comm]

theorem characterEnd_one : characterEnd H finite hω ψ hψ 1 = 𝟙 _ := by
  apply end_ext
  intro a
  rw [lineScalar_characterEnd]
  rfl

theorem characterEnd_bijective : Function.Bijective (characterEnd H finite hω ψ hψ) := by
  constructor
  · intro χ τ e
    ext a
    exact (lineScalar_characterEnd H finite hω ψ hψ χ a).symm.trans
      ((congrArg (fun f : A ⟶ A => lineScalar H finite f.hom.hom a) e).trans
        (lineScalar_characterEnd H finite hω ψ hψ τ a))
  intro f
  let F : V ⟶ V := f.hom.hom
  let s := lineScalar H finite F
  have one : s 1 = 1 := by
    have u : unitMap H finite ψ ≫ F = unitMap H finite ψ :=
      congrArg (fun m : 𝟙_ (TwistedGradedVec ω hω) ⟶ (A).X => m.hom) (IsMonHom.one_hom f.hom)
    let v := unitVector (k := k) (rfl : (1 : G) = 1)
    have t := congrArg (fun m => m.app ⟨1⟩ v ⟨H.one_mem⟩) u
    change F.app ⟨1⟩ ((unitMap H finite ψ).app ⟨1⟩ v) ⟨H.one_mem⟩ =
      (unitMap H finite ψ).app ⟨1⟩ v ⟨H.one_mem⟩ at t
    erw [apply_lineScalar H finite F 1] at t
    unfold v at t
    erw [unitMap_one] at t
    exact mul_right_cancel₀ ((ψ 1 1)⁻¹).ne_zero (t.trans (one_mul _).symm)
  have mul (a b : H) : s (a*b) = s a * s b := by
    have e := lineScalar_mul H finite ψ ψ F
      (congrArg (fun m : (A).X ⊗ (A).X ⟶ (A).X => m.hom) (IsMonHom.mul_hom f.hom)) a b
    exact mul_left_cancel₀ (ψ a b).ne_zero (e.trans (mul_comm _ _))
  have nz (a : H) : s a ≠ 0 := by
    intro e
    have t := mul a a⁻¹
    rw [mul_inv_cancel,one,e,zero_mul] at t
    exact one_ne_zero t
  let χ : H →* kˣ := MonoidHom.mk' (fun a => Units.mk0 (s a) (nz a)) fun a b => Units.ext (mul a b)
  exact ⟨χ, end_ext H finite hω ψ hψ fun a => lineScalar_characterEnd H finite hω ψ hψ χ a⟩

end CatLib.GradedVec.SubgroupAlgebra
