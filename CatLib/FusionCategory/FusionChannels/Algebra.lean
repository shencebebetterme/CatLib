/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:28:55 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.LineProduct
public import Mathlib.CategoryTheory.Monoidal.Mon

/-! # Algebra structures on sums of distinct simple lines

A list of supported channels with scalar structure constants defines
an algebra if rebracketing the multiplication gives the same vector.
A homogeneous component is the space of functions from the proof of
membership in the support, just as in the definition of a simple line.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionChannels
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I k : Type} [Fintype I] [DecidableEq I] [Field k] {N : FusionChannels I}

/-- Coefficients for a unital multiplication in allowed channels. -/
structure Multiplication (N : FusionChannels I) (k : Type) [Field k] where
  supp : Finset I
  vacuum : N.unit ∈ supp
  m : I → I → I → k
  support : ∀ {a b c}, m a b c ≠ 0 → a ∈ supp ∧ b ∈ supp ∧ c ∈ supp ∧ N.allows a b c
  left : ∀ a ∈ supp, m N.unit a a = 1
  right : ∀ a ∈ supp, m a N.unit a = 1

namespace Multiplication
variable (P : N.Multiplication k)

def space : GradedVec k I := by
  let V (i : I) := ModuleCat.of k (PLift (i ∈ P.supp) → k)
  refine ⟨Discrete.functor V,Set.toFinite _,fun i => ?_⟩
  exact inferInstanceAs (Module.Finite k (PLift (i ∈ P.supp) → k))

def vec (i : I) : Fiber P.space i := fun _ => 1

def coeff (i : I) : Fiber P.space i →ₗ[k] k :=
  if h : i ∈ P.supp then LinearMap.proj ⟨h⟩ else 0

theorem coeff_vec {i : I} (h : i ∈ P.supp) : P.coeff i (P.vec i) = 1 := by
  rw [coeff,dite_eq_left h]
  rfl

theorem coeff_smul (i : I) (x : Fiber P.space i) : P.coeff i x • P.vec i = x := by
  funext t
  rw [coeff,dite_eq_left t.down]
  exact mul_one (x t)

theorem coeff_injective (i : I) : Function.Injective (P.coeff i) :=
  fun x y h => by rw [← P.coeff_smul i x,← P.coeff_smul i y,h]

def unit : N.tensorUnit k ⟶ P.space :=
  hom fun i => if h : i = N.unit then by
    subst i
    exact N.unitCoeff.smulRight (P.vec N.unit)
  else 0

def product : N.tensor P.space P.space ⟶ P.space :=
  hom fun c => N.desc _ _ c fun a b =>
    (P.coeff a).smulRight ((P.coeff b).smulRight (P.m a b c • P.vec c))

theorem product_pure (a b c : I) (x : Fiber P.space a) (y : Fiber P.space b) :
    P.coeff c (component P.product c (N.pure _ _ a b c x y)) =
      P.coeff a x * P.coeff b y * P.m a b c := by
  simp only [product,component_hom,desc_pure,LinearMap.smulRight_apply]
  by_cases h : P.m a b c = 0
  · simp [h]
  obtain ⟨_,_,hc,w⟩ := P.support h
  rw [ite_eq_left w,LinearMap.smul_apply,LinearMap.smulRight_apply,map_smul,map_smul,map_smul,P.coeff_vec hc]
  simp only [smul_eq_mul,mul_one,mul_assoc]

theorem unit_vec (x : Fiber (N.tensorUnit k) N.unit) :
    P.coeff N.unit (component P.unit N.unit x) = N.unitCoeff x := by
  simp [unit,P.coeff_vec P.vacuum]

theorem unit_left : N.tensorHom P.unit (𝟙 P.space) ≫ P.product = N.leftUnitorHom P.space := by
  apply hom_ext
  intro c
  apply N.tensor_ext
  intro a b h x y
  by_cases z : N.unit = a
  · subst a
    have e : b = c := by simpa [N.unit_left] using h
    subst b
    apply P.coeff_injective c
    rw [component_comp,tensorHom_pure,P.product_pure,P.unit_vec,component_id,leftUnitorHom_pure,map_smul]
    by_cases hc : c ∈ P.supp
    · rw [P.left c hc,mul_one,smul_eq_mul]
    · simp [coeff,hc]
  · have hz : x = 0 := @Subsingleton.elim _ (GradedVec.line_off k z) _ _
    simp [hz]

theorem unit_right : N.tensorHom (𝟙 P.space) P.unit ≫ P.product = N.rightUnitorHom P.space := by
  apply hom_ext
  intro c
  apply N.tensor_ext
  intro a b h x y
  by_cases z : N.unit = b
  · subst b
    have e : a = c := by simpa [N.unit_right] using h
    subst a
    apply P.coeff_injective c
    rw [component_comp,tensorHom_pure,P.product_pure,P.unit_vec,component_id,rightUnitorHom_pure,map_smul]
    by_cases hc : c ∈ P.supp
    · rw [P.right c hc,mul_one,smul_eq_mul,mul_comm]
    · simp [coeff,hc]
  · have hz : y = 0 := @Subsingleton.elim _ (GradedVec.line_off k z) _ _
    simp [hz]

theorem commutes (symm : ∀ a b c, N.allows a b c = N.allows b a c)
    (R : I → I → I → k) (swap : ∀ a b c, R a b c * P.m b a c = P.m a b c) :
    N.crossingHom R P.space P.space ≫ P.product = P.product := by
  apply N.tensor_hom_ext
  intro a b c x y
  apply P.coeff_injective c
  rw [component_comp,crossingHom_pure _ symm,map_smul,map_smul,smul_eq_mul,
    P.product_pure,P.product_pure,← swap a b c]
  ring

variable (A : N.Recoupling k)

def Associative : Prop :=
  ∀ a b c d x, P.m a b x * P.m x c d = ∑ y, A.F a b c d x y * (P.m b c y * P.m a y d)

theorem assoc (h : P.Associative A) :
    N.tensorHom P.product (𝟙 P.space) ≫ P.product =
      assocHom A P.space P.space P.space ≫ N.tensorHom (𝟙 P.space) P.product ≫ P.product := by
  apply N.leftTriple_hom_ext
  intro a b c d t x y z
  apply P.coeff_injective d
  simp only [component_comp,tensorHom_pure,component_id,P.product_pure,assocHom_pure,
    map_sum,map_smul,smul_eq_mul]
  calc
    _ = (P.coeff a x * P.coeff b y * P.coeff c z) * (P.m a b t * P.m t c d) := by ring
    _ = _ := by
      rw [h,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intros
      ring

def algebra (h : P.Associative A) : Mon A.Space :=
  { X := P.space
    mon := {
      one := P.unit
      mul := P.product
      one_mul := P.unit_left
      mul_one := P.unit_right
      mul_assoc := P.assoc A h } }

end Multiplication
end CatLib.FusionChannels
