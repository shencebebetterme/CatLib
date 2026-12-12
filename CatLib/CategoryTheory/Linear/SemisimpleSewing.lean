module

public import CatLib.CategoryTheory.Semisimple.Multiplicity
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Factorization through simple objects

For a split linear abelian category and a finite semisimple source `X`,
composition gives `⨁ᵢ Hom(X,Sᵢ) ⊗ Hom(Sᵢ,Y) ≃ Hom(X,Y)`. An arbitrary
resolution of `𝟙 X` in simple objects computes the inverse. No enumeration
of all simples or choice of basis enters the forward map.

See Bakalov and Kirillov, *Lectures on Tensor Categories and Modular
Functors*, §1.1, for semisimple categories and §5.4 for sewing.
-/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple
open CategoryTheory Limits
open scoped Classical TensorProduct

section Summands
variable {C : Type*} [Category* C] [Preadditive C] {X : C}
    {I : Type*} {V : I → C} [HasBiproduct V] (e : X ≅ ⨁ V)

/-- Inclusion of the copy at `a`, transported along `X ≅ ⨁ V`. -/
def summandι (a : I) : V a ⟶ X := biproduct.ι V a ≫ e.inv

/-- Projection to the copy at `a`, transported along `X ≅ ⨁ V`. -/
def summandπ (a : I) : X ⟶ V a := e.hom ≫ biproduct.π V a

@[reassoc (attr := simp)]
theorem summandι_π_self (a : I) : summandι e a ≫ summandπ e a = 𝟙 (V a) := by
  simp [summandι, summandπ]

@[reassoc]
theorem summandι_π_ne {a b : I} (h : a ≠ b) : summandι e a ≫ summandπ e b = 0 := by
  simp [summandι, summandπ, biproduct.ι_π_ne V h]

/-- Resolution of the identity `∑ a, π a ≫ ι a = 𝟙 X` with repeated labels allowed. -/
theorem summand_total [Fintype I] : ∑ a, summandπ e a ≫ summandι e a = 𝟙 X := by
  simp only [summandπ, summandι, Category.assoc, ← Preadditive.comp_sum]
  simp_rw [← Category.assoc (biproduct.π _ _)]
  rw [← Preadditive.sum_comp, biproduct.total]
  simp

end Summands

open scoped DirectSum
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    {X X' Y Y' : C}

/-- The factorization space `⨁ᵢ Hom(X,Sᵢ) ⊗ₖ Hom(Sᵢ,Y)`. -/
abbrev Channels (X Y : C) := ⨁ i : SimpleClass C, (X ⟶ i.rep) ⊗[k] (i.rep ⟶ Y)

/-- Insert `f ⊗ g` in the channel indexed by `i`. -/
def channel (i : SimpleClass C) (f : X ⟶ i.rep) (g : i.rep ⟶ Y) : Channels k X Y :=
  DirectSum.lof k _ (fun j : SimpleClass C => (X ⟶ j.rep) ⊗[k] (j.rep ⟶ Y)) i (f ⊗ₜ[k] g)

/-- Linear extension of `f ⊗ g ↦ f ≫ g` on each summand. -/
def composeChannels (X Y : C) : Channels k X Y →ₗ[k] (X ⟶ Y) :=
  DirectSum.toModule k _ _ fun i : SimpleClass C => TensorProduct.lift (Linear.comp X i.rep Y)

@[simp] theorem composeChannels_channel (i : SimpleClass C) (f : X ⟶ i.rep) (g : i.rep ⟶ Y) :
    composeChannels k X Y (channel k i f g) = f ≫ g := by
  rw [composeChannels, channel, DirectSum.toModule_lof, TensorProduct.lift.tmul]
  rfl

variable (split : IsSplit k C)

include split in
/-- Schur's lemma moves an intermediate arrow `u : Sᵢ ⟶ Sⱼ` across the tensor sign. -/
theorem channel_slide {i j : SimpleClass C} (f : X ⟶ i.rep) (u : i.rep ⟶ j.rep)
    (g : j.rep ⟶ Y) : channel k i f (u ≫ g) = channel k j (f ≫ u) g := by
  by_cases z : u = 0
  · simp [channel, z]
  let := isIso_of_hom_simple z
  have h : i = j := by simpa using SimpleClass.of_eq_iff.mpr ⟨asIso u⟩
  subst j
  obtain ⟨r, hr⟩ := (split i.rep).2 (End.of u)
  have w : r • 𝟙 i.rep = u := by
    simpa [Algebra.algebraMap_eq_smul_one] using congrArg End.asHom hr
  simp [channel, ← w, TensorProduct.smul_tmul]

section Resolution
variable {I : Type*} [Fintype I] {s : I → SimpleClass C}
    (π : ∀ a, X ⟶ (s a).rep) (ι : ∀ a, (s a).rep ⟶ X)
    (total : ∑ a, π a ≫ ι a = 𝟙 X)

/-- Cutting a morphism `f` at the resolution `π,ι` contributes `π a ⊗ (ι a ≫ f)`. -/
def cutChannels (Y : C) : (X ⟶ Y) →ₗ[k] Channels k X Y :=
  ∑ a, (DirectSum.lof k _ (fun j : SimpleClass C => (X ⟶ j.rep) ⊗[k] (j.rep ⟶ Y)) (s a)).comp
    ((TensorProduct.mk k _ _ (π a)).comp (Linear.leftComp k Y (ι a)))

theorem cutChannels_apply (f : X ⟶ Y) :
    cutChannels k π ι Y f = ∑ a, channel k (s a) (π a) (ι a ≫ f) := by
  rw [cutChannels, LinearMap.sum_apply]
  rfl

include total in
theorem compose_cut (f : X ⟶ Y) :
    composeChannels k X Y (cutChannels k π ι Y f) = f := by
  rw [cutChannels_apply, map_sum]
  simp only [composeChannels_channel, ← Category.assoc, ← Preadditive.sum_comp, total,
    Category.id_comp]

include split total in
theorem cut_compose (z : Channels k X Y) :
    cutChannels k π ι Y (composeChannels k X Y z) = z := by
  suffices h : (cutChannels k π ι Y).comp (composeChannels k X Y) = LinearMap.id from
    DFunLike.congr_fun h z
  refine DirectSum.linearMap_ext _ fun i => TensorProduct.ext' fun f g => ?_
  change cutChannels k π ι Y (composeChannels k X Y (channel k i f g)) = channel k i f g
  rw [composeChannels_channel, cutChannels_apply]
  simp_rw [← Category.assoc (ι _) f, channel_slide k split, ← Category.assoc]
  unfold channel
  rw [← map_sum, ← TensorProduct.sum_tmul, ← Preadditive.sum_comp, total, Category.id_comp]

end Resolution

attribute [local instance] Abelian.hasFiniteBiproducts

include split in
theorem composeChannels_bijective (ss : IsFiniteSemisimple X) (Y : C) :
    Function.Bijective (composeChannels k X Y) := by
  obtain ⟨n, v, ⟨e⟩⟩ := ss.exists_rep_decomposition
  exact Function.bijective_iff_has_inverse.mpr
    ⟨cutChannels k (s := v) (summandπ e) (summandι e) Y,
      cut_compose k split _ _ (summand_total e), compose_cut k _ _ (summand_total e)⟩

/-- Composition through simple channels is a linear equivalence for finite
semisimple `X`. The target `Y` is arbitrary. -/
def compositionEquiv (ss : IsFiniteSemisimple X) (Y : C) : Channels k X Y ≃ₗ[k] (X ⟶ Y) :=
  LinearEquiv.ofBijective (composeChannels k X Y) (composeChannels_bijective k split ss Y)

@[simp] theorem compositionEquiv_channel (ss : IsFiniteSemisimple X) (i : SimpleClass C)
    (f : X ⟶ i.rep) (g : i.rep ⟶ Y) :
    compositionEquiv k split ss Y (channel k i f g) = f ≫ g :=
  composeChannels_channel k i f g

/-- Any resolution `∑ π a ≫ ι a = 𝟙 X` gives the same inverse, including
resolutions with different multiplicity index types. -/
theorem compositionEquiv_symm_apply (ss : IsFiniteSemisimple X) {I : Type*} [Fintype I]
    {s : I → SimpleClass C} (π : ∀ a, X ⟶ (s a).rep) (ι : ∀ a, (s a).rep ⟶ X)
    (total : ∑ a, π a ≫ ι a = 𝟙 X) (f : X ⟶ Y) :
    (compositionEquiv k split ss Y).symm f = ∑ a, channel k (s a) (π a) (ι a ≫ f) := by
  apply (compositionEquiv k split ss Y).injective
  rw [LinearEquiv.apply_symm_apply, map_sum]
  simp only [compositionEquiv_channel, ← Category.assoc, ← Preadditive.sum_comp, total,
    Category.id_comp]

/-- The maps `a : X' ⟶ X` and `b : Y ⟶ Y'` act separately on the two Hom factors. -/
def mapChannels (a : X' ⟶ X) (b : Y ⟶ Y') : Channels k X Y →ₗ[k] Channels k X' Y' :=
  DirectSum.lmap fun i : SimpleClass C =>
    TensorProduct.map (Linear.leftComp k i.rep a) (Linear.rightComp k i.rep b)

/-- Naturality of composition, contravariantly in `X` and covariantly in `Y`. -/
theorem composeChannels_natural (a : X' ⟶ X) (b : Y ⟶ Y') (z : Channels k X Y) :
    composeChannels k X' Y' (mapChannels k a b z) = a ≫ composeChannels k X Y z ≫ b := by
  suffices h : (composeChannels k X' Y').comp (mapChannels k a b) =
      (Linear.leftComp k Y' a).comp ((Linear.rightComp k X b).comp (composeChannels k X Y)) from
    DFunLike.congr_fun h z
  refine DirectSum.linearMap_ext _ fun i => TensorProduct.ext' fun f g => ?_
  simp [composeChannels, mapChannels]

end CatLib.Semisimple
