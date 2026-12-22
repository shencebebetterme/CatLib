/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 10:03:27 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Bitransitive.Actions
public import CatLib.TensorCategory.Module.RegularInterchange
public import CatLib.FusionCategory.Pointed.CentralLineMap

/-! # The translation square evaluated on two homogeneous lines -/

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
local notation "M" => RightModules P.alg.X
local notation "m" => RightModules.regular P.alg.X

variable {X Y : Untwisted k Γ}

local instance : MonoidalCategoryStruct (Discrete Γ ⥤ ModuleCat k) :=
  (diagramConvolution k Γ).toMonoidalCategoryStruct

omit [Finite Γ] in
private theorem off_line {a : Γ} (e : X ≅ D a) {i : Γ} (ne : a ≠ i)
    (x : X.obj.obj ⟨i⟩) : x = 0 := by
  let u := (ObjectProperty.ι _).mapIso e
  apply ((u.app ⟨i⟩).toLinearEquiv).injective
  exact (line_off k ne).elim _ _

private theorem nonzero_at {a : Γ} (ha : a ∈ P.H) (e : X ≅ D a)
    (f : X ⊙ₗ m ≅ m) :
    ∃ v : X.obj.obj ⟨a⟩, (RightModules.element P.alg X f.hom).hom.app ⟨a⟩ v ⟨ha⟩ ≠ 0 := by
  let g := RightModules.element P.alg X f.hom
  have ng : g ≠ 0 := by
    intro eq
    have z : f.hom = 0 := by
      rw [← (RightModules.element P.alg X).symm_apply_apply f.hom,show RightModules.element P.alg X f.hom = 0 from eq]
      apply Monad.Algebra.Hom.ext
      rw [RightModules.element_symm]
      change (0 : X ⟶ B) ▷ (B) ≫ μ[(B)] = 0
      simp
    let := P.regular_simple
    exact Simple.not_isZero (m) (Limits.IsZero.of_epi_eq_zero f.hom z)
  have ne : e.inv ≫ g ≠ 0 := by simpa using ng
  refine ⟨e.inv.hom.app ⟨a⟩ (lineVector (k := k) a),fun h => ne ?_⟩
  exact (fromLineEquiv (B) a).injective (show (e.inv ≫ g).hom.app ⟨a⟩
    (lineVector (k := k) a) = 0 from funext (fun _ => h))

theorem square_scaled_iff (w : kˣ) {a b : Γ} (ha : a ∈ P.H) (hb : b ∈ P.H) (ab : a*b=b*a)
    (e : X ≅ D a) (d : Y ≅ D b)
    (f : X ⊙ₗ m ≅ m) (g : Y ⊙ₗ m ≅ m) :
    let c : X ⊗ Y ⟶ Y ⊗ X := ObjectProperty.homMk ((w : k) • Interchange.flip X.obj Y.obj)
    ((αₗ X Y (m)).inv ≫ c ⊵ₗ m ≫ (αₗ Y X (m)).hom) ≫ Y ⊴ₗ f.hom ≫ g.hom =
      X ⊴ₗ g.hom ≫ f.hom ↔ P.ψ ⟨a,ha⟩ ⟨b,hb⟩ = w * P.ψ ⟨b,hb⟩ ⟨a,ha⟩ := by
  intro c
  rw [RightModules.element_square]
  let u := RightModules.element P.alg X f.hom
  let v := RightModules.element P.alg Y g.hom
  let s := c ≫ (v ⊗ₘ u) ≫ μ[(B)]
  let t := (u ⊗ₘ v) ≫ μ[(B)]
  change s = t ↔ _
  let draw := multiplication P.H (Set.toFinite _) P.ψ
  have test (x : X.obj.obj ⟨a⟩) (y : Y.obj.obj ⟨b⟩) (i : PLift (a*b ∈ P.H)) :
      let z := pureTensor X.obj Y.obj rfl x y
      s.hom.app ⟨a*b⟩ z i = t.hom.app ⟨a*b⟩ z i ↔
        ((w * P.ψ ⟨b,hb⟩ ⟨a,ha⟩ : kˣ) : k) * v.hom.app ⟨b⟩ y ⟨hb⟩ * u.hom.app ⟨a⟩ x ⟨ha⟩ =
        (P.ψ ⟨a,ha⟩ ⟨b,hb⟩ : k) * u.hom.app ⟨a⟩ x ⟨ha⟩ * v.hom.app ⟨b⟩ y ⟨hb⟩ := by
    intro z
    change draw.app ⟨a*b⟩ ((v.hom ⊗ₘ u.hom).app _ ((w : k) • (Interchange.flip X.obj Y.obj).app _ z)) i =
      draw.app ⟨a*b⟩ ((u.hom ⊗ₘ v.hom).app _ z) i ↔ _
    unfold z
    rw [map_smul,map_smul,Pi.smul_apply,smul_eq_mul,Units.val_mul, mul_assoc (w : k), mul_assoc (w : k),
      Interchange.flip_pure _ _ _ ab,tensorHom_pureTensor,tensorHom_pureTensor]
    exact iff_of_eq (congrArg₂ Eq
      (congrArg ((w : k) * ·) (multiplication_apply P.H (Set.toFinite _) P.ψ hb ha ab.symm (v.hom.app _ y) (u.hom.app _ x) i))
      (multiplication_apply P.H (Set.toFinite _) P.ψ ha hb rfl (u.hom.app _ x) (v.hom.app _ y) i))
  constructor
  · intro h
    obtain ⟨x,nx⟩ := P.nonzero_at ha e f
    obtain ⟨y,ny⟩ := P.nonzero_at hb d g
    have q := (test x y ⟨P.H.mul_mem ha hb⟩).mp (by rw [h])
    rw [mul_right_comm] at q
    exact Units.ext (mul_right_cancel₀ nx (mul_right_cancel₀ ny q)).symm
  · intro h
    apply ObjectProperty.hom_ext
    apply homogeneousTensor_ext X.obj Y.obj
    intro i j x y
    by_cases hi : a = i
    · subst i
      by_cases hj : b = j
      · subst j
        funext w
        apply (test x y w).mpr
        rw [h,mul_right_comm]
      rw [off_line d hj y]
      simp
    rw [off_line e hi x]
    simp

theorem square_iff {a b : Γ} (ha : a ∈ P.H) (hb : b ∈ P.H) (ab : a*b=b*a)
    (e : X ≅ D a) (d : Y ≅ D b) (p : Interchange.Compatible X.obj Y.obj)
    (f : X ⊙ₗ m ≅ m) (g : Y ⊙ₗ m ≅ m) :
    let c : X ⊗ Y ≅ Y ⊗ X := ObjectProperty.isoMk _ (Interchange.swap p)
    ((αₗ X Y (m)).inv ≫ c.hom ⊵ₗ m ≫ (αₗ Y X (m)).hom) ≫ Y ⊴ₗ f.hom ≫ g.hom =
      X ⊴ₗ g.hom ≫ f.hom ↔ P.ψ ⟨a,ha⟩ ⟨b,hb⟩ = P.ψ ⟨b,hb⟩ ⟨a,ha⟩ := by
  simpa only [Units.val_one,one_smul,one_mul] using! P.square_scaled_iff 1 ha hb ab e d f g

end SubgroupDatum
end CatLib.TwistedGradedVec
