/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 21:15:10 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.LineProduct

/-! # Biproduct decomposition of two homogeneous lines

In a multiplicity-free tensor product, the canonical inclusions and
projections exhibit `L a ⊗ L b` as the biproduct of its allowed output
lines. The index type can enumerate those outputs in any order, including
the empty family. The maps are the ones used to read recoupling coefficients.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace CatLib.FusionChannels

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] (N : FusionChannels I) (a b : I)

/-- Two different channels are orthogonal, `ιᵢ ≫ πⱼ = 0` for `i ≠ j`. -/
@[reassoc] theorem lineIncl_proj_off {i j : I} (h : i ≠ j) :
    N.lineIncl (k := k) a b i ≫ N.lineProj a b j = 0 := by
  apply from_line_ext
  simp [N.lineProj_generator_off a b h.symm]

/-- A morphism out of the tensor product is determined by restricting it
to the allowed inclusions `L c ⟶ L a ⊗ L b`. -/
theorem lineTensor_ext_of_inclusions {X : GradedVec k I}
    {f g : N.tensor (GradedVec.line k a) (GradedVec.line k b) ⟶ X}
    (h : ∀ c, N.allows a b c → N.lineIncl a b c ≫ f = N.lineIncl a b c ≫ g) :
    f = g := by
  apply N.lineTensor_hom_ext
  intro c hc
  simpa only [component_comp, lineIncl_generator] using
    congrArg (fun u => component u c (lineOne c)) (h c hc)

section Enumerated
variable {J : Type} (e : J ↪ I) (outputs : ∀ c, N.allows a b c ↔ c ∈ Set.range e)

/-- The bicone on the tensor product with legs `πⱼ,ιⱼ` in degree `e j`. -/
def lineTensorBicone (outputs : ∀ c, N.allows a b c ↔ c ∈ Set.range e) :
    Bicone (fun j => GradedVec.line k (e j)) where
  pt := N.tensor (GradedVec.line k a) (GradedVec.line k b)
  π j := N.lineProj a b (e j)
  ι j := N.lineIncl a b (e j)
  ι_π i j := by
    by_cases h : i = j
    · subst j
      simp [lineIncl_proj, (outputs (e i)).mpr ⟨i, rfl⟩]
    · simpa only [dite_eq_right h] using N.lineIncl_proj_off (k := k) a b (e.injective.ne h)

variable [Fintype J]
include outputs in
/-- Resolution of the identity `∑ j, πⱼ ≫ ιⱼ = 𝟙 (L a ⊗ L b)`. -/
theorem lineProj_incl_total :
    (∑ j, N.lineProj (k := k) a b (e j) ≫ N.lineIncl a b (e j)) = 𝟙 _ := by
  classical
  apply N.lineTensor_ext_of_inclusions
  intro c hc
  obtain ⟨i, rfl⟩ := (outputs c).mp hc
  rw [Preadditive.comp_sum, Finset.sum_eq_single i]
  · rw [← Category.assoc, lineIncl_proj, ite_eq_left hc, Category.id_comp, Category.comp_id]
  · intro j _ hj
    rw [N.lineIncl_proj_off_assoc a b (e.injective.ne hj.symm), zero_comp]
  · simp

/-- The channel bicone is simultaneously a product and coproduct. -/
def lineTensorBiconeIsBilimit :
    (N.lineTensorBicone (k := k) a b e outputs).IsBilimit :=
  isBilimitOfTotal _ (N.lineProj_incl_total a b e outputs)

end Enumerated

attribute [local instance] Abelian.hasFiniteBiproducts

variable (P : I → Prop) [DecidablePred P] (outputs : ∀ c, N.allows a b c ↔ P c)

/-- The canonical decomposition `L a ⊗ L b ≅ ⨁ (i : {c // P c}), L i.val`
when `P` describes the allowed outputs. -/
def lineTensorIsoBiproduct (outputs : ∀ c, N.allows a b c ↔ P c) :
    N.tensor (GradedVec.line k a) (GradedVec.line k b) ≅
      ⨁ fun i : {c // P c} => GradedVec.line k i.val :=
  biproduct.uniqueUpToIso _ (N.lineTensorBiconeIsBilimit (k := k) a b
    (Function.Embedding.subtype P) (fun c => by simpa using outputs c))

/-- The forward isomorphism reads the coefficient of each channel. -/
@[reassoc (attr := simp)] theorem lineTensorIsoBiproduct_hom_π (i : {c // P c}) :
    (N.lineTensorIsoBiproduct (k := k) a b P outputs).hom ≫
      biproduct.π (fun j : {c // P c} => GradedVec.line k j.val) i = N.lineProj a b i.val :=
  biproduct.lift_π _ _

/-- The inverse isomorphism inserts each line into its prescribed degree. -/
@[reassoc (attr := simp)] theorem ι_lineTensorIsoBiproduct_inv (i : {c // P c}) :
    biproduct.ι (fun j : {c // P c} => GradedVec.line k j.val) i ≫
      (N.lineTensorIsoBiproduct a b P outputs).inv = N.lineIncl a b i.val :=
  biproduct.ι_desc _ _

end CatLib.FusionChannels
