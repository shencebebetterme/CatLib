/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.Models.GradedVec.Finiteness
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.TensorProduct.Finite

/-! # Tensor products from multiplicity-free fusion rules

A permitted channel `(a,b;c)` contributes one copy of `X a ⊗ Y b` to the
degree-`c` component. All index sets are finite, so a finite product of the
summands implements their direct sum.

In the `FusionChannels/` folder, `Associator`, `Coherence` and `Unitors` build
the monoidal structure assembled in `Category`. The Ising and Fibonacci examples
also use `Braiding`, `Duality` and `Ribbon`. The decomposition of products of
simple lines in `LineProduct` gives the S-matrix computation in `Modularity`.
-/

@[expose] public section

universe z
noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace CatLib

/-- A multiplicity-free fusion table with distinguished unit. The Boolean
`allows a b c` records whether the simple `c` occurs in `a ⊗ b`. -/
structure FusionChannels (I : Type z) [DecidableEq I] where
  unit : I
  allows : I → I → I → Bool
  unit_left (a c : I) : allows unit a c = decide (a = c)
  unit_right (a c : I) : allows a unit c = decide (a = c)

namespace FusionChannels

variable {I k : Type z} [Fintype I] [DecidableEq I] [Field k] (N : FusionChannels I)

/-- The degree-`a` vector space of a graded object. -/
abbrev Fiber (X : GradedVec k I) (a : I) := X.obj.obj ⟨a⟩

/-- Pairs of input labels which contribute to the output `c`. -/
abbrev Inputs (c : I) := {p : I × I // N.allows p.1 p.2 c}

/-- Realize the fusion table on arbitrary graded vector spaces by linear extension. -/
def tensor (X Y : GradedVec k I) : GradedVec k I := by
  let V (c : I) := ModuleCat.of k ((p : N.Inputs c) → Fiber X p.val.1 ⊗[k] Fiber Y p.val.2)
  refine ⟨Discrete.functor V, Set.toFinite _, fun c ↦ ?_⟩
  exact inferInstanceAs (Module.Finite k ((p : N.Inputs c) → Fiber X p.val.1 ⊗[k] Fiber Y p.val.2))

/-- The homogeneous pure tensor of `x` and `y` in the channel `(a,b;c)`. A forbidden
channel contributes the zero vector. -/
def pure (X Y : GradedVec k I) (a b c : I) :
    Fiber X a →ₗ[k] Fiber Y b →ₗ[k] Fiber (N.tensor X Y) c :=
  if h : N.allows a b c then
    (TensorProduct.mk k _ _).compr₂ (LinearMap.single k
      (fun p : N.Inputs c ↦ (Fiber X p.val.1 ⊗[k] Fiber Y p.val.2)) ⟨(a,b),h⟩)
  else 0

/-- A bilinear map out of each admissible channel extends to a linear map out of
the entire component. Its arguments may take arbitrary values on forbidden channels. -/
def desc (X Y : GradedVec k I) {E : Type*} [AddCommGroup E] [Module k E] (c : I)
    (f : ∀ a b : I, Fiber X a →ₗ[k] Fiber Y b →ₗ[k] E) :
    Fiber (N.tensor X Y) c →ₗ[k] E :=
  LinearMap.lsum k _ k (fun p : N.Inputs c ↦ TensorProduct.lift (f p.val.1 p.val.2))

@[simp] theorem desc_pure (X Y : GradedVec k I) {E : Type*} [AddCommGroup E] [Module k E] (a b c : I)
    (f : ∀ a b : I, Fiber X a →ₗ[k] Fiber Y b →ₗ[k] E) (x : Fiber X a) (y : Fiber Y b) :
    N.desc X Y c f (N.pure X Y a b c x y) = if N.allows a b c then f a b x y else 0 := by
  by_cases h : N.allows a b c
  · rw [ite_eq_left h]
    unfold pure desc
    rw [dite_eq_left h]
    let V (p : N.Inputs c) := (Fiber X p.val.1 ⊗[k] Fiber Y p.val.2)
    let φ (p : N.Inputs c) : V p →ₗ[k] E := TensorProduct.lift (f p.val.1 p.val.2)
    exact LinearMap.lsum_piSingle k V k φ (⟨(a,b),h⟩ : N.Inputs c) (x ⊗ₜ[k] y)
  · simp [pure, h]

/-- Linear maps on a component agree if they agree on homogeneous pure tensors. -/
theorem tensor_ext (X Y : GradedVec k I) {E : Type*} [AddCommGroup E] [Module k E] (c : I)
    {f g : Fiber (N.tensor X Y) c →ₗ[k] E}
    (h : ∀ a b (_ : N.allows a b c) (x : Fiber X a) (y : Fiber Y b),
      f (N.pure X Y a b c x y) = g (N.pure X Y a b c x y)) : f = g := by
  apply LinearMap.pi_ext'
  rintro ⟨⟨a,b⟩, hab⟩
  apply TensorProduct.ext'
  intro x y
  have hxy := h a b hab x y
  unfold pure at hxy
  rw [dite_eq_left hab] at hxy
  exact hxy

section
omit [Fintype I] [DecidableEq I]

/-- Assemble homogeneous linear maps into a morphism of graded vector spaces. -/
def hom {X Y : GradedVec k I} (f : ∀ a, Fiber X a →ₗ[k] Fiber Y a) : X ⟶ Y :=
  ObjectProperty.homMk (Discrete.natTrans fun i ↦ ModuleCat.ofHom (f i.as))

/-- The linear map induced by `f` on the homogeneous component of degree `a`. -/
abbrev component {X Y : GradedVec k I} (f : X ⟶ Y) (a : I) := (f.hom.app ⟨a⟩).hom

@[simp] theorem component_hom {X Y : GradedVec k I} (f : ∀ a, Fiber X a →ₗ[k] Fiber Y a)
    (a : I) : component (hom f) a = f a := rfl

theorem hom_ext {X Y : GradedVec k I} {f g : X ⟶ Y}
    (h : ∀ a, component f a = component g a) : f = g := by
  apply (GradedVec.IsFinite k I).ι.map_injective
  apply NatTrans.ext
  funext ⟨a⟩
  exact ModuleCat.hom_ext (h a)

@[simp] theorem component_comp {X Y Z : GradedVec k I} (f : X ⟶ Y) (g : Y ⟶ Z) (a : I)
    (x : Fiber X a) : component (f ≫ g) a x = component g a (component f a x) := rfl

@[simp] theorem component_id (X : GradedVec k I) (a : I) (x : Fiber X a) :
    component (𝟙 X) a x = x := rfl

end

/-- Tensor degree-preserving maps on their two inputs. -/
def tensorHom {X Y X' Y' : GradedVec k I} (f : X ⟶ X') (g : Y ⟶ Y') :
    N.tensor X Y ⟶ N.tensor X' Y' :=
  hom fun c ↦ N.desc X Y c fun a b ↦ (N.pure X' Y' a b c).compl₁₂ (component f a) (component g b)

@[simp] theorem tensorHom_pure {X Y X' Y' : GradedVec k I} (f : X ⟶ X') (g : Y ⟶ Y')
    (a b c : I) (x : Fiber X a) (y : Fiber Y b) :
    component (N.tensorHom f g) c (N.pure X Y a b c x y) =
      N.pure X' Y' a b c (component f a x) (component g b y) := by
  by_cases h : N.allows a b c
  · simp [tensorHom, h]
  · simp [pure, h]

/-- A map out of `(X ⊗ Y) ⊗ Z` is determined on all homogeneous triple tensors. -/
theorem leftTriple_hom_ext (X Y Z : GradedVec k I) {W : GradedVec k I}
    {f g : N.tensor (N.tensor X Y) Z ⟶ W}
    (h : ∀ a b c d e (x : Fiber X a) (y : Fiber Y b) (z : Fiber Z c),
      component f d (N.pure (N.tensor X Y) Z e c d (N.pure X Y a b e x y) z) =
      component g d (N.pure (N.tensor X Y) Z e c d (N.pure X Y a b e x y) z)) : f = g := by
  apply hom_ext
  intro d
  apply N.tensor_ext
  intro e c _ xy z
  let insert := (N.pure (N.tensor X Y) Z e c d).flip z
  have eq : (component f d).comp insert = (component g d).comp insert :=
    N.tensor_ext X Y e fun a b _ x y ↦ h a b c d e x y z
  exact DFunLike.congr_fun eq xy

/-- A map out of `X ⊗ (Y ⊗ Z)` is determined on all homogeneous triple tensors. -/
theorem rightTriple_hom_ext (X Y Z : GradedVec k I) {W : GradedVec k I}
    {f g : N.tensor X (N.tensor Y Z) ⟶ W}
    (h : ∀ a b c d e (x : Fiber X a) (y : Fiber Y b) (z : Fiber Z c),
      component f d (N.pure X (N.tensor Y Z) a e d x (N.pure Y Z b c e y z)) =
      component g d (N.pure X (N.tensor Y Z) a e d x (N.pure Y Z b c e y z))) : f = g := by
  apply hom_ext
  intro d
  apply N.tensor_ext
  intro a e _ x yz
  let insert := N.pure X (N.tensor Y Z) a e d x
  have eq : (component f d).comp insert = (component g d).comp insert :=
    N.tensor_ext Y Z e fun b c _ y z ↦ h a b c d e x y z
  exact DFunLike.congr_fun eq yz

end FusionChannels
end CatLib
