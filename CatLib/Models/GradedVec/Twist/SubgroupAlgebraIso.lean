/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 11:49:02 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.SubgroupAlgebraCoefficients
public import CatLib.CategoryTheory.Monoidal.AlgebraIso

/-! # Isomorphisms of twisted subgroup algebras

With H fixed, changing a basis by e_a ↦ s(a)e_a identifies k_ψ[H] and
k_φ[H] exactly when ψ(a,b)s(ab) = s(a)s(b)φ(a,b). This also applies to
unnormalized cocycles and cochains. See EGNO, *Tensor Categories*, §7.4.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec.SubgroupAlgebra
open CategoryTheory MonoidalCategory
open scoped Classical MonObj
universe u
variable {k G : Type u} [Field k] [Group G] (H : Subgroup G) (finite : (H : Set G).Finite)
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
local notation "Vₕ" => ObjectProperty.FullSubcategory.obj (supportedLines k (H : Set G) finite)

/-- The scalar of a degree-preserving map on the line k_a ⊂ k[H]. -/
def lineScalar (f : Vₕ ⟶ Vₕ) (a : H) : k :=
  f.app ⟨a.val⟩ (basisVector H finite a) ⟨a.property⟩

/-- Each graded linear map acts diagonally as x_a ↦ s(a)x_a. -/
theorem apply_lineScalar (f : Vₕ ⟶ Vₕ) (a : H) (x : (Vₕ).obj ⟨a.val⟩) :
    f.app ⟨a.val⟩ x ⟨a.property⟩ = lineScalar H finite f a * x ⟨a.property⟩ := by
  conv_lhs => rw [eq_smul_basisVector H finite a x]
  rw [map_smul]
  exact mul_comm _ _

theorem lineScalar_ne_zero (e : Vₕ ≅ Vₕ) (a : H) : lineScalar H finite e.hom a ≠ 0 := by
  have eq := congrArg (fun f : Vₕ ⟶ Vₕ => f.app ⟨a.val⟩ (basisVector H finite a) ⟨a.property⟩) e.hom_inv_id
  change e.inv.app _ (e.hom.app _ _) _ = 1 at eq
  rw [apply_lineScalar H finite e.inv a] at eq
  exact fun z => one_ne_zero (eq.symm.trans (mul_eq_zero_of_right _ z))

variable {ω : G → G → G → kˣ} (hω : IsAssociatorCocycle ω)
  (ψ φ : H → H → kˣ) (hψ : IsSubgroupAlgebraCochain ω H ψ) (hφ : IsSubgroupAlgebraCochain ω H φ)
local notation "Aψ" => algebra H finite ψ hψ hω
local notation "Aφ" => algebra H finite φ hφ hω

/-- A multiplicative graded endomorphism satisfies the scalar multiplication law on each pair of lines. -/
theorem lineScalar_mul (f : Vₕ ⟶ Vₕ)
    (hf : multiplication H finite ψ ≫ f = (f ⊗ₘ f) ≫ multiplication H finite φ) (a b : H) :
    (ψ a b : k) * lineScalar H finite f (a*b) =
      lineScalar H finite f a * lineScalar H finite f b * (φ a b : k) := by
  let x := basisVector (k := k) H finite a
  let y := basisVector (k := k) H finite b
  let v := pureTensor Vₕ Vₕ rfl x y
  have eq := congrArg (fun m : Vₕ ⊗ Vₕ ⟶ Vₕ => m.app ⟨a.val*b.val⟩ v ⟨(a*b).property⟩) hf
  change f.app _ ((multiplication H finite ψ).app _ v) _ =
    (multiplication H finite φ).app _ ((f ⊗ₘ f).app _ v) _ at eq
  dsimp only [v] at eq
  erw [apply_lineScalar H finite f ⟨a.val*b.val, (a*b).property⟩, tensorHom_pureTensor,
    multiplication_apply H finite ψ a.property b.property,
    multiplication_apply H finite φ a.property b.property] at eq
  change lineScalar H finite f (a*b) * (↑(ψ a b) * (1 : k) * 1) =
    (φ a b : k) * lineScalar H finite f a * lineScalar H finite f b at eq
  simpa only [mul_one, mul_assoc, mul_comm, mul_left_comm] using eq

/-- An algebra isomorphism sends e_a to s(a)e_a with
ψ(a,b)s(ab) = s(a)s(b)φ(a,b). -/
theorem exists_rescaling_of_iso (e : Aψ ≅ Aφ) :
    ∃ s : H → kˣ, ∀ a b, ψ a b * s (a*b) = s a * s b * φ a b := by
  let t : Vₕ ≅ Vₕ := (IsFinite k G).ι.mapIso ((Mon.forget (TwistedGradedVec ω hω)).mapIso e)
  refine ⟨fun a => Units.mk0 _ (lineScalar_ne_zero H finite t a), fun a b => Units.ext ?_⟩
  exact lineScalar_mul H finite ψ φ t.hom
    (congrArg (fun f : (Aψ).X ⊗ (Aψ).X ⟶ (Aφ).X => f.hom) (IsMonHom.mul_hom e.hom.hom)) a b

/-- Scaling the basis by s(a) with ψ(a,b)s(ab) = s(a)s(b)φ(a,b)
defines an actual isomorphism of monoid objects in Vec_G^ω. -/
def isoOfRescaling (s : H → kˣ) (rescale : ∀ a b, ψ a b * s (a*b) = s a * s b * φ a b) :
    Aψ ≅ Aφ := by
  let r (g : G) := if h : g ∈ H then s ⟨g,h⟩ else 1
  let t := gradeScaleIso r Vₕ
  let e : (Aψ).X ≅ (Aφ).X := ObjectProperty.isoMk _ t
  apply algebraIsoOfMul e
  apply ObjectProperty.hom_ext (IsFinite k G)
  change multiplication H finite ψ ≫ t.hom = (t.hom ⊗ₘ t.hom) ≫ multiplication H finite φ
  apply homogeneousTensor_ext
  intro a b x y
  by_cases ha : a ∈ H
  · by_cases hb : b ∈ H
    · funext p
      simp only [NatTrans.comp_app, ModuleCat.comp_apply, tensorHom_pureTensor]
      change (r (a*b) : k) * (multiplication H finite ψ).app ⟨a*b⟩ (pureTensor Vₕ Vₕ rfl x y) p = _
      erw [multiplication_apply H finite ψ ha hb, multiplication_apply H finite φ ha hb]
      change (r (a*b) : k) * _ = (φ ⟨a,ha⟩ ⟨b,hb⟩ : k) * ((r a : k) * x ⟨ha⟩) * ((r b : k) * y ⟨hb⟩)
      simp only [r, dite_eq_left (H.mul_mem ha hb), dite_eq_left ha, dite_eq_left hb]
      have eq := congrArg Units.val (rescale ⟨a,ha⟩ ⟨b,hb⟩)
      simp only [Units.val_mul] at eq
      linear_combination (x ⟨ha⟩ * y ⟨hb⟩) * eq
    · simp [off_zero H finite hb y]
  · simp [off_zero H finite ha x]

/-- For fixed H, the isomorphism classes of subgroup algebras are the
multiplication cochains modulo changes of homogeneous basis. -/
theorem iso_iff_rescaling : Nonempty (Aψ ≅ Aφ) ↔
    ∃ s : H → kˣ, ∀ a b, ψ a b * s (a*b) = s a * s b * φ a b :=
  ⟨fun ⟨e⟩ => exists_rescaling_of_iso H finite hω ψ φ hψ hφ e,
    fun ⟨s, hs⟩ => ⟨isoOfRescaling H finite hω ψ φ hψ hφ s hs⟩⟩

end CatLib.GradedVec.SubgroupAlgebra
