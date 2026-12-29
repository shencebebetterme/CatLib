/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels

/-! # Tensor products with fusion multiplicities

Each admissible basis index of a fusion space contributes a copy of the
ordinary vector-space tensor product. The number of admissible indices
may depend on all three simple labels.
-/

@[expose] public section

universe z
noncomputable section
open CategoryTheory CatLib
open CatLib.FusionChannels
open scoped TensorProduct
namespace CatLib.FusionMultiplicity

/-- A table of fusion channels, indexed by a finite set of possible
multiplicity labels. The tensor unit has a unique basis index. -/
structure Rules (I : Type z) (M : Type) [DecidableEq I] [DecidableEq M] where
  unit : I
  unitSlot : M
  allows : I → I → I → M → Bool
  unit_left (a c : I) (i : M) : allows unit a c i = decide (a = c ∧ i = unitSlot)
  unit_right (a c : I) (i : M) : allows a unit c i = decide (a = c ∧ i = unitSlot)

namespace Rules
variable {I : Type z} {M : Type} {k : Type z} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] [Field k] (N : Rules I M)

/-- Basis indices of the fusion space for a single trivalent vertex. -/
abbrev Slot (a b c : I) := {i : M // N.allows a b c i}

abbrev Inputs (c : I) := {p : I × I × M // N.allows p.1 p.2.1 c p.2.2}

def tensor (X Y : GradedVec k I) : GradedVec k I := by
  let V (c : I) := ModuleCat.of k ((p : N.Inputs c) → Fiber X p.val.1 ⊗[k] Fiber Y p.val.2.1)
  refine ⟨Discrete.functor V, Set.toFinite _, fun c => ?_⟩
  exact inferInstanceAs (Module.Finite k ((p : N.Inputs c) → Fiber X p.val.1 ⊗[k] Fiber Y p.val.2.1))

/-- Insert a pure tensor in its designated multiplicity channel. -/
def pure (X Y : GradedVec k I) (a b c : I) (i : M) :
    Fiber X a →ₗ[k] Fiber Y b →ₗ[k] Fiber (N.tensor X Y) c :=
  if h : N.allows a b c i then
    (TensorProduct.mk k _ _).compr₂ (LinearMap.single k
      (fun p : N.Inputs c => Fiber X p.val.1 ⊗[k] Fiber Y p.val.2.1) ⟨(a,b,i),h⟩)
  else 0

/-- Extend bilinear maps from each multiplicity channel. -/
def desc (X Y : GradedVec k I) {E : Type*} [AddCommGroup E] [Module k E] (c : I)
    (f : ∀ (a b : I) (_ : M), Fiber X a →ₗ[k] Fiber Y b →ₗ[k] E) :
    Fiber (N.tensor X Y) c →ₗ[k] E :=
  LinearMap.lsum k _ k (fun p : N.Inputs c => TensorProduct.lift (f p.val.1 p.val.2.1 p.val.2.2))

@[simp] theorem desc_pure (X Y : GradedVec k I) {E : Type*} [AddCommGroup E] [Module k E]
    (a b c : I) (i : M) (f : ∀ (a b : I) (_ : M), Fiber X a →ₗ[k] Fiber Y b →ₗ[k] E)
    (x : Fiber X a) (y : Fiber Y b) :
    N.desc X Y c f (N.pure X Y a b c i x y) = if N.allows a b c i then f a b i x y else 0 := by
  by_cases h : N.allows a b c i
  · rw [ite_eq_left h]; unfold pure desc; rw [dite_eq_left h]
    let V (p : N.Inputs c) := Fiber X p.val.1 ⊗[k] Fiber Y p.val.2.1
    let φ (p : N.Inputs c) : V p →ₗ[k] E := TensorProduct.lift (f p.val.1 p.val.2.1 p.val.2.2)
    exact LinearMap.lsum_piSingle k V k φ (⟨(a,b,i),h⟩ : N.Inputs c) (x ⊗ₜ[k] y)
  · simp [pure, h]

theorem tensor_ext (X Y : GradedVec k I) {E : Type*} [AddCommGroup E] [Module k E] (c : I)
    {f g : Fiber (N.tensor X Y) c →ₗ[k] E}
    (h : ∀ (a b : I) (i : M) (_ : N.allows a b c i) (x : Fiber X a) (y : Fiber Y b),
      f (N.pure X Y a b c i x y) = g (N.pure X Y a b c i x y)) : f = g := by
  apply LinearMap.pi_ext'
  rintro ⟨⟨a,b,i⟩, hi⟩
  apply TensorProduct.ext'
  intro x y
  have eq := h a b i hi x y
  unfold pure at eq
  rw [dite_eq_left hi] at eq
  exact eq

/-- Tensor the graded maps separately in each label and multiplicity. -/
def tensorHom {X Y X' Y' : GradedVec k I} (f : X ⟶ X') (g : Y ⟶ Y') :
    N.tensor X Y ⟶ N.tensor X' Y' :=
  hom fun c => N.desc X Y c fun a b i => (N.pure X' Y' a b c i).compl₁₂ (component f a) (component g b)

@[simp] theorem tensorHom_pure {X Y X' Y' : GradedVec k I} (f : X ⟶ X') (g : Y ⟶ Y')
    (a b c : I) (i : M) (x : Fiber X a) (y : Fiber Y b) :
    component (N.tensorHom f g) c (N.pure X Y a b c i x y) =
      N.pure X' Y' a b c i (component f a x) (component g b y) := by
  by_cases hi : N.allows a b c i
  · simp [tensorHom, hi]
  · simp [pure, hi]

theorem leftTriple_hom_ext (X Y Z : GradedVec k I) {W : GradedVec k I}
    {f g : N.tensor (N.tensor X Y) Z ⟶ W}
    (h : ∀ (a b c d e : I) (i j : M) (x : Fiber X a) (y : Fiber Y b) (z : Fiber Z c),
      component f d (N.pure _ Z e c d j (N.pure X Y a b e i x y) z) =
      component g d (N.pure _ Z e c d j (N.pure X Y a b e i x y) z)) : f = g := by
  apply hom_ext; intro d
  apply N.tensor_ext; intro e c j _ xy z
  let insert := (N.pure (N.tensor X Y) Z e c d j).flip z
  have eq : (component f d).comp insert = (component g d).comp insert :=
    N.tensor_ext X Y e fun a b i _ x y => h a b c d e i j x y z
  exact DFunLike.congr_fun eq xy

theorem rightTriple_hom_ext (X Y Z : GradedVec k I) {W : GradedVec k I}
    {f g : N.tensor X (N.tensor Y Z) ⟶ W}
    (h : ∀ (a b c d e : I) (i j : M) (x : Fiber X a) (y : Fiber Y b) (z : Fiber Z c),
      component f d (N.pure X _ a e d j x (N.pure Y Z b c e i y z)) =
      component g d (N.pure X _ a e d j x (N.pure Y Z b c e i y z))) : f = g := by
  apply hom_ext; intro d
  apply N.tensor_ext; intro a e j _ x yz
  let insert := N.pure X (N.tensor Y Z) a e d j x
  have eq : (component f d).comp insert = (component g d).comp insert :=
    N.tensor_ext Y Z e fun b c i _ y z => h a b c d e i j x y z
  exact DFunLike.congr_fun eq yz
end Rules
end CatLib.FusionMultiplicity
