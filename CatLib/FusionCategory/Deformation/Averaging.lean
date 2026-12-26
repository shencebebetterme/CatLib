/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The averaging homotopy for the third Davydov-Yetter cohomology.
-/
public import CatLib.FusionCategory.Deformation.KeyLemma
public import CatLib.FusionCategory.Deformation.Sliding
public import CatLib.TensorCategory.PivotalDim

@[expose] public section
/-! # Averaging over a frame of simple objects with two-sided duals -/

namespace CatLib.TensorCategory.Ocneanu

open CategoryTheory MonoidalCategory

universe w v u

/-- A finite family `S` of split, pairwise disjoint objects with two-sided duals `S'`, such
that every object is a direct sum of copies of the `S i` and of copies of the `S' i`, with
weights `w i` that are proportional to the right traces of the identities on linked members:
whenever `S j` maps nontrivially to some `S i ⊗ X` and `s • tr (S i) = t • tr (S j)` then
`w i * s = w j * t`. -/
structure AveragingData (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] where
  /-- the index type -/
  I : Type u
  /-- finiteness -/
  [fintype : Fintype I]
  /-- the members -/
  S : I → C
  /-- the duals -/
  S' : I → C
  /-- first pairings -/
  [pairing : ∀ i, ExactPairing (S i) (S' i)]
  /-- second pairings -/
  [pairing' : ∀ i, ExactPairing (S' i) (S i)]
  frame : SquaredNorm.IsFrame k S
  frame' : SquaredNorm.IsFrame k S'
  decomp : ∀ V : C, Nonempty (SquaredNorm.Decomp S V)
  decomp' : ∀ V : C, Nonempty (SquaredNorm.Decomp S' V)
  /-- the weights -/
  w : I → k
  link : ∀ (i j : I) (X : C) (f : S j ⟶ S i ⊗ X), f ≠ 0 → ∀ s t : k,
    s • Pivotal.rightTrace (S i) (S' i) (𝟙 (S i)) = t • Pivotal.rightTrace (S j) (S' j) (𝟙 (S j)) →
      w i * s = w j * t

namespace AveragingData

attribute [local instance] AveragingData.fintype AveragingData.pairing AveragingData.pairing'

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (d : AveragingData k C)

/-- The weighted partial trace over the first tensor factor: for a family
`t U : U ⊗ B ⟶ U ⊗ B'` the morphism `∑ i, w i • ptr_{S i} (t (S i)) : B ⟶ B'`. -/
noncomputable def avg {B B' : C} (t : ∀ U : C, U ⊗ B ⟶ U ⊗ B') : B ⟶ B' :=
  ∑ i, d.w i • Pivotal.leftPartialTrace (d.S i) (d.S' i) (t (d.S i))

/-- The natural endomorphism of the identity functor attached to the weights: the weighted sum
of the left traces of the identities of the members, acting on the left of `B`. -/
noncomputable def zeta (B : C) : B ⟶ B :=
  ∑ i, d.w i • ((λ_ B).inv ≫
    Pivotal.leftTrace (d.S i) (d.S' i) (𝟙 (d.S i)) ▷ B ≫ (λ_ B).hom)

/-- **Sliding lemma.**  For a family `t U : U ⊗ B ⟶ U ⊗ B'` natural in
`U`, the weighted partial trace of `t (S i ⊗ X)` over `S i` is `X ◁` the weighted partial
trace of `t (S j)`. -/
theorem slide (X : C) {B B' : C} (t : ∀ U : C, U ⊗ B ⟶ U ⊗ B')
    (ht : ∀ {U U' : C} (g : U ⟶ U'), g ▷ B ≫ t U' = t U ≫ g ▷ B') :
    d.avg (fun U => (α_ U X B).inv ≫ t (U ⊗ X) ≫ (α_ U X B').hom) = X ◁ d.avg t :=
  sum_smul_leftPartialTrace_tensor d.S d.S' d.frame d.frame' d.w d.link X (fun _ => d.decomp _)
    (fun _ => d.decomp' _) t ht

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- `zeta` is the weighted partial trace of the family of identities. -/
theorem zeta_eq_avg (B : C) : d.zeta B = d.avg (fun U => 𝟙 (U ⊗ B)) := by
  simp only [zeta, avg, Pivotal.leftPartialTrace_id]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The weighted partial trace commutes with composition on the source side. -/
theorem avg_comp_left {B₀ B B' : C} (g : B₀ ⟶ B) (t : ∀ U : C, U ⊗ B ⟶ U ⊗ B') :
    d.avg (fun U => U ◁ g ≫ t U) = g ≫ d.avg t := by
  simp only [avg, Pivotal.leftPartialTrace_comp_left, Preadditive.comp_sum, Linear.comp_smul]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The weighted partial trace commutes with composition on the target side. -/
theorem avg_comp_right {B B' B₁ : C} (t : ∀ U : C, U ⊗ B ⟶ U ⊗ B') (g : B' ⟶ B₁) :
    d.avg (fun U => t U ≫ U ◁ g) = d.avg t ≫ g := by
  simp only [avg, Pivotal.leftPartialTrace_comp_right, Preadditive.sum_comp, Linear.smul_comp]

/-- The weighted partial trace commutes with right whiskering. -/
theorem avg_whiskerRight {B B' : C} (t : ∀ U : C, U ⊗ B ⟶ U ⊗ B') (Z : C) :
    d.avg (fun U => (α_ U B Z).inv ≫ t U ▷ Z ≫ (α_ U B' Z).hom) = d.avg t ▷ Z := by
  simp only [avg, Pivotal.leftPartialTrace_whiskerRight, sum_whiskerRight,
    MonoidalLinear.smul_whiskerRight]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- `zeta` is natural. -/
theorem zeta_naturality {B B' : C} (f : B ⟶ B') : f ≫ d.zeta B' = d.zeta B ≫ f := by
  simp only [zeta, Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Category.assoc, Category.assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc,
    leftUnitor_inv_naturality_assoc]

/-- `zeta` on a tensor product acts on the left factor. -/
theorem zeta_tensor (X B : C) : d.zeta (X ⊗ B) = d.zeta X ▷ B := by
  simp only [zeta, sum_whiskerRight]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MonoidalLinear.smul_whiskerRight]
  congr 1
  monoidal

/-- `zeta` is balanced: on a tensor product it also acts on the right factor (the sliding
lemma for the identity family). -/
theorem zeta_tensor' (X B : C) : d.zeta (X ⊗ B) = X ◁ d.zeta B := by
  rw [zeta_eq_avg, zeta_eq_avg, ← d.slide X (fun U => 𝟙 (U ⊗ B)) (fun g => by simp)]
  congr 1
  funext U
  simp

end AveragingData

end CatLib.TensorCategory.Ocneanu
