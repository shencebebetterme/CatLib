/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import Mathlib.RingTheory.Bialgebra.Primitive
public import Mathlib.RingTheory.Coalgebra.GroupLike
public import Mathlib.RingTheory.Finiteness.Cofinite
public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Coalgebras and Hopf algebras in EGNO -/

@[expose] public section
namespace CatLib

open Coalgebra TensorProduct

variable (k : Type*) [Field k]

/-- A right coaction of the coalgebra `A` on the vector space `V` has values in
`V ⊗ A`. Its two laws express coassociativity and the right counit law. -/
structure RightCoaction (A V : Type*) [AddCommGroup A] [Module k A] [Coalgebra k A]
    [AddCommGroup V] [Module k V] where
  coact : V →ₗ[k] V ⊗[k] A
  coassoc : (TensorProduct.assoc k V A A).toLinearMap ∘ₗ coact.rTensor A ∘ₗ coact =
    (Coalgebra.comul (R := k)).lTensor V ∘ₗ coact
  counit : (Coalgebra.counit (R := k)).lTensor V ∘ₗ coact = (TensorProduct.mk k V k).flip 1

/-- A coalgebra `A` is a right comodule over itself with coaction Δ. -/
def RightCoaction.regular (A : Type*) [AddCommGroup A] [Module k A] [Coalgebra k A] :
    RightCoaction k A A where
  coact := Coalgebra.comul
  coassoc := Coalgebra.coassoc
  counit := Coalgebra.lTensor_counit_comp_comul

/-- A submodule `W` is stable under `ρ` if the coaction of every element of `W`
lies in the image of `W ⊗ A` in `V ⊗ A`. -/
def RightCoaction.IsStable {A V : Type*} [AddCommGroup A] [Module k A] [Coalgebra k A]
    [AddCommGroup V] [Module k V] (ρ : RightCoaction k A V) (W : Submodule k V) : Prop :=
  ∀ v ∈ W, ρ.coact v ∈ LinearMap.range (W.subtype.rTensor A)

/-- A coalgebra is cosemisimple (§1.13.4) when every finite-dimensional comodule
is semisimple. Equivalently, every stable vector subspace has a stable complement.
As for pointedness, it suffices to test the standard spaces of every finite dimension. -/
def IsCosemisimpleCoalgebra (A : Type*) [AddCommGroup A] [Module k A] [Coalgebra k A] : Prop :=
  ∀ (n : ℕ) (ρ : RightCoaction k A (Fin n → k)) (W : Submodule k (Fin n → k)),
    ρ.IsStable k W → ∃ U : Submodule k (Fin n → k), ρ.IsStable k U ∧ IsCompl W U

/-- In the category of finite-dimensional right comodules of `A`, each simple
comodule has dimension one. We test on `Fin n → k`, one vector space of each dimension. -/
def IsPointedCoalgebra (A : Type*) [AddCommGroup A] [Module k A] [Coalgebra k A] : Prop :=
  ∀ (n : ℕ) (ρ : RightCoaction k A (Fin n → k)), n ≠ 0 →
    (∀ W : Submodule k (Fin n → k), ρ.IsStable k W → W = ⊥ ∨ W = ⊤) → n = 1

/-- For grouplikes `g` and `h`, every scalar multiple of their difference is
`(g,h)`-skew-primitive. These span the trivial skew-primitives in EGNO 1.9.11. -/
theorem trivialSkewPrimitive {A : Type*} [AddCommGroup A] [Module k A] [Coalgebra k A]
    {g h : A} (hg : IsGroupLikeElem k g) (hh : IsGroupLikeElem k h) (c : k) :
    IsSkewPrimitiveElem k g h (c • (g - h)) := by
  apply IsSkewPrimitiveElem.smul
  apply IsSkewPrimitiveElem.of_comul_eq_tmul_add_tmul hg.counit_eq_one hh.counit_eq_one
  rw [map_sub, hg.comul_eq_tmul_self, hh.comul_eq_tmul_self, tmul_sub, sub_tmul]
  abel

/-- The finite dual is the subspace of linear forms `f` on `A` that vanish on some
two-sided ideal of finite codimension. The ideal may depend on `f`. -/
def finiteDual (A : Type*) [Ring A] [Algebra k A] : Submodule k (A →ₗ[k] k) where
  carrier := { f | ∃ I : TwoSidedIdeal A, (I.asIdeal.restrictScalars k).CoFG ∧ ∀ x ∈ I, f x = 0 }
  zero_mem' := ⟨⊤, by rw [TwoSidedIdeal.top_asIdeal, Submodule.restrictScalars_top]; exact Submodule.CoFG.top, fun _ _ ↦ rfl⟩
  add_mem' := by
    intro f g hf hg
    obtain ⟨I, hI, hf⟩ := hf
    obtain ⟨J, hJ, hg⟩ := hg
    have inf_eq : ((I ⊓ J).asIdeal.restrictScalars k) =
        I.asIdeal.restrictScalars k ⊓ J.asIdeal.restrictScalars k := by
      ext x
      exact TwoSidedIdeal.mem_inf A
    refine ⟨I ⊓ J, inf_eq ▸ Submodule.CoFG.inf hI hJ, ?_⟩
    intro x hx
    change f x + g x = 0
    rw [hf x ((TwoSidedIdeal.mem_inf A).mp hx).1, hg x ((TwoSidedIdeal.mem_inf A).mp hx).2, add_zero]
  smul_mem' := by
    intro r f hf
    obtain ⟨I, hI, hf⟩ := hf
    exact ⟨I, hI, fun x hx ↦ by simp [hf x hx]⟩

/-- EGNO asks that the antipode of `H` be bijective. Mathlib's `HopfAlgebra`
supplies both convolution identities; this predicate records the additional condition. -/
def HasBijectiveAntipode (H : Type*) [Ring H] [HopfAlgebra k H] : Prop :=
  Function.Bijective (HopfAlgebra.antipode k (A := H))

/-- For a nonzero parameter `q` with `q ≠ ±1`, Definition 5.6.4 gives the
symmetric quantum integer indexed by `n`. -/
def quantumInteger (q : kˣ) (n : ℤ) : k :=
  ((q : k) ^ n - (q : k) ^ (-n)) / ((q : k) - (q : k)⁻¹)

/-- Reversing the sign of the index changes the sign of the quantum integer. -/
theorem quantumInteger_neg (q : kˣ) (n : ℤ) :
    quantumInteger k q (-n) = - quantumInteger k q n := by
  simp only [quantumInteger, neg_neg, ← neg_div, neg_sub]

/-- Conjecture 5.11.7 for a fixed finite-dimensional pointed Hopf algebra `H`
in characteristic zero. The generating set includes grouplikes and all elements
skew-primitive for any ordered pair of grouplikes. -/
def pointedHopfGenerationConjecture (H : Type*) [Ring H] [HopfAlgebra k H]
    [CharZero k] [FiniteDimensional k H] : Prop :=
  HasBijectiveAntipode k H → IsPointedCoalgebra k H →
    Algebra.adjoin k { x : H | IsGroupLikeElem k x ∨
      ∃ g h : GroupLike k H, IsSkewPrimitiveElem k g.val h.val x } = ⊤

end CatLib
