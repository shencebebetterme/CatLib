/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:01:54 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeylWord
public import CatLib.HopfAlgebra.Quantum.RootFactorInverse
public import CatLib.HopfAlgebra.Quantum.IntegralTensor

/-! # Ordered products of conjugated root factors

Each letter supplies a simple-root factor, transported by the preceding
prefix of the word. The first letter acts first in the product of factors
and last in the Weyl operator. With these conventions, a single-letter
coboundary identity telescopes along arbitrary words.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule.Weyl
open CategoryTheory TensorProduct RootSeries
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] {D : Datum k ι}
variable (X Y : WeightModule D) (hX : X.HasIntegralWeights) (hY : Y.HasIntegralWeights)
local notation "V" => X.obj.V ⊗[k] Y.obj.V

/-- Weyl word acting on both factors separately. -/
def tensorWord (l : List ι) : V ≃ₗ[k] V :=
  TensorProduct.congr (word X hX l) (word Y hY l)

@[simp] theorem tensorWord_nil : tensorWord X Y hX hY [] = LinearEquiv.refl _ _ := by
  simp [tensorWord]

theorem tensorWord_append (l m : List ι) :
    tensorWord X Y hX hY (l ++ m) =
      (tensorWord X Y hX hY m).trans (tensorWord X Y hX hY l) := by
  rw [tensorWord, word_append, word_append, TensorProduct.congr_trans]; rfl

theorem tensorWord_cons (i : ι) (l : List ι) :
    tensorWord X Y hX hY (i :: l) =
      (tensorWord X Y hX hY l).trans (tensorWord X Y hX hY [i]) :=
  tensorWord_append X Y hX hY [i] l

/-- Transport of one simple-root factor by a Weyl word. -/
def rootFactor (l : List ι) (i : ι) : V ≃ₗ[k] V :=
  ((tensorWord X Y hX hY l).symm.trans (simpleRootFactor X Y i)).trans
    (tensorWord X Y hX hY l)

@[simp] theorem rootFactor_nil (i : ι) : rootFactor X Y hX hY [] i = simpleRootFactor X Y i := by
  rw [rootFactor, tensorWord_nil]; rfl

theorem rootFactor_tensorWord (l : List ι) (i : ι) (v : V) :
    rootFactor X Y hX hY l i (tensorWord X Y hX hY l v) =
      tensorWord X Y hX hY l (simpleRootFactor X Y i v) := by
  rw [rootFactor, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

theorem rootFactor_append (l m : List ι) (i : ι) (v : V) :
    rootFactor X Y hX hY (l ++ m) i (tensorWord X Y hX hY l v) =
      tensorWord X Y hX hY l (rootFactor X Y hX hY m i v) := by
  obtain ⟨w,rfl⟩ := (tensorWord X Y hX hY m).surjective v
  rw [rootFactor_tensorWord,
    ← LinearEquiv.trans_apply w,
    ← tensorWord_append,
    rootFactor_tensorWord, tensorWord_append, LinearEquiv.trans_apply]

theorem rootFactor_tmul (l : List ι) (i : ι) (x : X.obj.V) (y : Y.obj.V) :
    rootFactor X Y hX hY l i (x ⊗ₜ[k] y) =
      ∑ n ∈ Finset.range (RootSeries.bound X Y i + 1), coefficient D i n •
        (X.obj.ρ (rootVector D l .pos i n) x ⊗ₜ[k] Y.obj.ρ (rootVector D l .neg i n) y) := by
  simp only [rootFactor, tensorWord, LinearEquiv.trans_apply, TensorProduct.congr_symm_tmul,
    simpleRootFactor_tmul, map_sum, map_smul, TensorProduct.congr_tmul,
    ← word_conj_dp hX, ← word_conj_dp hY, LinearEquiv.conj_apply_apply]

theorem rootFactor_symm_tmul (l : List ι) (i : ι) (x : X.obj.V) (y : Y.obj.V) :
    (rootFactor X Y hX hY l i).symm (x ⊗ₜ[k] y) =
      ∑ n ∈ Finset.range (RootSeries.bound X Y i + 1), inverseCoefficient D i n •
        (X.obj.ρ (rootVector D l .pos i n) x ⊗ₜ[k] Y.obj.ρ (rootVector D l .neg i n) y) := by
  simp only [rootFactor, tensorWord, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    TensorProduct.congr_symm_tmul, simpleRootFactor_symm_tmul, map_sum, map_smul,
    TensorProduct.congr_tmul, ← word_conj_dp hX, ← word_conj_dp hY, LinearEquiv.conj_apply_apply]

/-- The product for the remaining letters after an initial prefix. -/
def factorsFrom : List ι → List ι → V ≃ₗ[k] V
  | _, [] => LinearEquiv.refl _ _
  | l, i :: m => (rootFactor X Y hX hY l i).trans (factorsFrom (l ++ [i]) m)

/-- Ordered product of root factors along a word. -/
def factors (l : List ι) : V ≃ₗ[k] V := factorsFrom X Y hX hY [] l

@[simp] theorem factors_nil : factors X Y hX hY [] = LinearEquiv.refl _ _ := rfl

theorem factorsFrom_append (l m n : List ι) (v : V) :
    factorsFrom X Y hX hY (l ++ m) n (tensorWord X Y hX hY l v) =
      tensorWord X Y hX hY l (factorsFrom X Y hX hY m n v) := by
  induction n generalizing m v with
  | nil => rfl
  | cons i n ih =>
    rw [factorsFrom, factorsFrom, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      rootFactor_append, List.append_assoc, ih]

theorem factors_cons (i : ι) (l : List ι) (v : V) :
    factors X Y hX hY (i :: l) v =
      tensorWord X Y hX hY [i] (factors X Y hX hY l
        ((tensorWord X Y hX hY [i]).symm (simpleRootFactor X Y i v))) := by
  rw [factors, factorsFrom, LinearEquiv.trans_apply, rootFactor_nil, factors,
    ← factorsFrom_append, LinearEquiv.apply_symm_apply]
  rfl

section Naturality
variable {X Y} {X' Y' : WeightModule D} (hX' : X'.HasIntegralWeights) (hY' : Y'.HasIntegralWeights)
  (f : X ⟶ X') (g : Y ⟶ Y')

theorem tensorWord_natural (l : List ι) (v : V) :
    TensorProduct.map f.val.hom.hom g.val.hom.hom (tensorWord X Y hX hY l v) =
      tensorWord X' Y' hX' hY' l (TensorProduct.map f.val.hom.hom g.val.hom.hom v) := by
  induction v using TensorProduct.inductionOn with
  | tmul x y => simp only [tensorWord, congr_tmul, map_tmul, word_natural hX hX', word_natural hY hY']
  | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]

theorem rootFactor_natural (l : List ι) (i : ι) (v : V) :
    TensorProduct.map f.val.hom.hom g.val.hom.hom (rootFactor X Y hX hY l i v) =
      rootFactor X' Y' hX' hY' l i (TensorProduct.map f.val.hom.hom g.val.hom.hom v) := by
  obtain ⟨w,rfl⟩ := (tensorWord X Y hX hY l).surjective v
  rw [rootFactor_tensorWord, tensorWord_natural hX hY hX' hY', tensorWord_natural hX hY hX' hY',
    rootFactor_tensorWord, simpleRootFactor_naturality X Y i f g]

theorem factorsFrom_natural (l m : List ι) (v : V) :
    TensorProduct.map f.val.hom.hom g.val.hom.hom (factorsFrom X Y hX hY l m v) =
      factorsFrom X' Y' hX' hY' l m (TensorProduct.map f.val.hom.hom g.val.hom.hom v) := by
  induction m generalizing l v with
  | nil => rfl
  | cons i m ih =>
    rw [factorsFrom, factorsFrom, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      ih, rootFactor_natural hX hY hX' hY']

theorem factors_natural (l : List ι) (v : V) :
    TensorProduct.map f.val.hom.hom g.val.hom.hom (factors X Y hX hY l v) =
      factors X' Y' hX' hY' l (TensorProduct.map f.val.hom.hom g.val.hom.hom v) :=
  factorsFrom_natural hX hY hX' hY' f g [] l v
end Naturality

section Grading
variable [CharZero k]

theorem tensorWord_proj (l : List ι) (a : ι → ℤ) (v : V) :
    (X.p.tensor Y.p).proj (degree D l a) (tensorWord X Y hX hY l v) =
      tensorWord X Y hX hY l ((X.p.tensor Y.p).proj a v) := by
  let t := tensorWord X Y hX hY l
  let p := X.p.tensor Y.p
  let s : Module.End k (X.obj.tensor Y.obj).V := t.toLinearMap
  suffices e : p.proj (degree D l a) * s = s * p.proj a from
    LinearMap.congr_fun e v
  apply p.basis.ext
  rintro ⟨b,c⟩
  rw [Module.End.mul_apply, Module.End.mul_apply, WeightBasis.proj_basis]
  have hb := word_proj hX l (X.p.degree b) (X.p.basis b)
  have hc := word_proj hY l (Y.p.degree c) (Y.p.basis c)
  rw [WeightBasis.proj_basis, ite_eq_left rfl] at hb hc
  have h := X.proj_tmul Y hb hc
  rw [← degree_add] at h
  have he := p.projectors.apply_of_mem (b := degree D l (X.p.degree b + Y.p.degree c))
    (x := t (p.basis (b,c))) ⟨_, by
      erw [Module.Basis.tensorProduct_apply X.p.basis Y.p.basis]
      exact h⟩ (degree D l a)
  have hi : Function.Injective (degree D l) :=
    Function.LeftInverse.injective (degree_reverse D l)
  change p.proj (degree D l a) _ = _ at he
  change p.proj (degree D l a) (t (p.basis (b,c))) =
    t (if X.p.degree b + Y.p.degree c = a then p.basis (b,c) else 0)
  rw [he, hi.eq_iff]
  split <;> simp

theorem rootFactor_proj (l : List ι) (i : ι) (a : ι → ℤ) (v : V) :
    (X.p.tensor Y.p).proj a (rootFactor X Y hX hY l i v) =
      rootFactor X Y hX hY l i ((X.p.tensor Y.p).proj a v) := by
  obtain ⟨w,rfl⟩ := (tensorWord X Y hX hY l).surjective v
  obtain ⟨b,rfl⟩ := Function.RightInverse.surjective (degree_reverse' D l) a
  rw [rootFactor_tensorWord, tensorWord_proj, tensorWord_proj, rootFactor_tensorWord,
    simpleRootFactor_proj]

theorem factorsFrom_proj (l m : List ι) (a : ι → ℤ) (v : V) :
    (X.p.tensor Y.p).proj a (factorsFrom X Y hX hY l m v) =
      factorsFrom X Y hX hY l m ((X.p.tensor Y.p).proj a v) := by
  induction m generalizing l v with
  | nil => rfl
  | cons i m ih =>
    rw [factorsFrom, LinearEquiv.trans_apply, LinearEquiv.trans_apply, ih, rootFactor_proj]

theorem factors_proj (l : List ι) (a : ι → ℤ) (v : V) :
    (X.p.tensor Y.p).proj a (factors X Y hX hY l v) =
      factors X Y hX hY l ((X.p.tensor Y.p).proj a v) := factorsFrom_proj X Y hX hY [] l a v

end Grading

section Coboundary
variable [CharZero k]

/-- The single-letter tensor identity implies the tensor identity for any word. -/
theorem factors_word_of_coboundary
    (h : ∀ (i : ι) (v : V), simpleRootFactor X Y i (operator (X.tensor Y) i v) =
      TensorProduct.map (operator X i) (operator Y i) v)
    (l : List ι) (v : V) :
    factors X Y hX hY l (word (X.tensor Y) (hX.tensor hY) l v) =
      tensorWord X Y hX hY l v := by
  induction l with
  | nil => rw [tensorWord_nil]; rfl
  | cons i l ih =>
    have he (u : V) : simpleRootFactor X Y i (operator (X.tensor Y) i u) =
        tensorWord X Y hX hY [i] u := h i u
    rw [factors_cons, word_cons, LinearEquiv.trans_apply, equiv_apply, he,
      LinearEquiv.symm_apply_apply, ih, tensorWord_cons X Y hX hY i l, LinearEquiv.trans_apply]

end Coboundary
end CatLib.QuantumGroup.Lusztig.WeightModule.Weyl
