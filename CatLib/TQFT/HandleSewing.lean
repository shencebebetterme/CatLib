module

public import CatLib.TQFT.Blocks

/-!
# Nonseparating sewing of categorical blocks

Cutting a handle exposes two marked points `Xᵢ, Xᵢᘁ`. The positive crossing
moves the pair from the end of the boundary list past the previous handles
and labels. The handle biproduct then sums the channels. Cutting projects
back and uses the inverse crossing, without a dimension factor.

See Bakalov–Kirillov, *Lectures on Tensor Categories and Modular Functors*,
§§5.4–5.5, on sewing and the description of higher genus blocks.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped Classical DirectSum
namespace CatLib
set_option backward.isDefEq.respectTransparency false

section Components
variable (k : Type*) [Field k] {I : Type*} [Fintype I]
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [HasFiniteBiproducts C] [Linear k D]
    (F : C ⥤ D) [F.Additive] (V : I → C) (Z : D)

/-- Projecting a map to `F(⨁ᵢ Vᵢ)` to each `F(Vᵢ)` is a linear equivalence
for any additive functor. Its inverse sums the components against the images of the inclusions. -/
def mappedBiproductComponents :
    (Z ⟶ F.obj (⨁ V)) ≃ₗ[k] (∀ i : I, Z ⟶ F.obj (V i)) where
  toFun f i := f ≫ F.map (biproduct.π V i)
  invFun f := ∑ i, f i ≫ F.map (biproduct.ι V i)
  left_inv f := by
    simp_rw [Category.assoc, ← F.map_comp]
    rw [← Preadditive.comp_sum, ← F.map_sum, biproduct.total, F.map_id, Category.comp_id]
  right_inv f := by
    funext j
    dsimp only
    rw [Preadditive.sum_comp, Finset.sum_eq_single j]
    · rw [Category.assoc, ← F.map_comp, biproduct.ι_π_self, F.map_id, Category.comp_id]
    · intro i _ h
      rw [Category.assoc, ← F.map_comp, biproduct.ι_π_ne _ h, F.map_zero, comp_zero]
    · simp
  map_add' f g := by funext i; simp
  map_smul' c f := by funext i; simp

theorem mappedBiproductComponents_apply (f : Z ⟶ F.obj (⨁ V)) (i : I) :
    mappedBiproductComponents k F V Z f i = f ≫ F.map (biproduct.π V i) := rfl

/-- A component supported in the `i`-th summand is inserted by `F(ιᵢ)`. -/
theorem mappedBiproductComponents_single (i : I) (f : Z ⟶ F.obj (V i)) :
    (mappedBiproductComponents k F V Z).symm (Pi.single i f) =
      f ≫ F.map (biproduct.ι V i) := by
  rw [LinearEquiv.symm_apply_eq]
  funext j
  rw [mappedBiproductComponents_apply, Category.assoc, ← F.map_comp]
  by_cases h : j = i
  · subst j
    simp
  · rw [Pi.single_eq_of_ne h, biproduct.ι_π_ne _ (Ne.symm h), F.map_zero, comp_zero]

end Components

namespace ModularFunctor
variable (k : Type*) [Field k] (C : Type*) [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)]
attribute [local instance] Abelian.hasFiniteBiproducts
local notation "S" => SimpleClass C
local notation "H" => handle k C

/-- The direct sum of the twice-marked blocks of the cut surface. -/
abbrev cutHandle (g : ℕ) (L : List C) :=
  ⨁ i : S, block k C g (L ++ [i.rep, (i.repᘁ : C)])

/-- Expose a leading handle, using `replicate (g + 1) H = H :: replicate g H`. -/
def exposeHandle (g : ℕ) (L : List C) :
    word (List.replicate (g + 1) H ++ L) ≅ H ⊗ word (List.replicate g H ++ L) :=
  eqToIso (by rw [List.replicate_succ]; rfl)

variable [BraidedCategory C]

/-- Bring the two new labels together and move their tensor product to
the front by the positive crossing `β(A, X ⊗ Xᘁ)`. -/
def pairToFront (g : ℕ) (L : List C) (X : C) :
    word (List.replicate g H ++ (L ++ [X, (Xᘁ : C)])) ≅
      (X ⊗ (Xᘁ : C)) ⊗ word (List.replicate g H ++ L) :=
  eqToIso (congrArg word (List.append_assoc (List.replicate g H) L [X, (Xᘁ : C)]).symm) ≪≫
    (wordAppendIso _ [X, (Xᘁ : C)]).symm ≪≫
    whiskerLeftIso _ (whiskerLeftIso X (ρ_ (Xᘁ : C))) ≪≫ β_ _ _

/-- Nonseparating sewing, `⨁ᵢ V(g,L ++ [Xᵢ,Xᵢᘁ]) ≃ₗ[k] V(g+1,L)`.
The direct sum and its inverse keep each simple channel separately. -/
def handleSewing (g : ℕ) (L : List C) : cutHandle k C g L ≃ₗ[k] block k C (g+1) L :=
  (DirectSum.congrLinearEquiv (fun i : S =>
    Linear.homCongr k (Iso.refl (𝟙_ C)) (pairToFront k C g L i.rep))) ≪≫ₗ
  DirectSum.linearEquivFunOnFintype k _ _ ≪≫ₗ
  (mappedBiproductComponents k (tensorRight (word (List.replicate g H ++ L)))
    (fun i : S => i.rep ⊗ (i.repᘁ : C)) (𝟙_ C)).symm ≪≫ₗ
  Linear.homCongr k (Iso.refl (𝟙_ C)) (exposeHandle k C g L).symm

/-- Sewing a single channel moves its pair to the front, then inserts it by
the corresponding inclusion `ιᵢ ▷ A` for the remaining word `A`. -/
theorem handleSewing_lof (g : ℕ) (L : List C) (i : S)
    (f : block k C g (L ++ [i.rep, (i.repᘁ : C)])) :
    handleSewing k C g L
        (DirectSum.lof k S (fun j : S => block k C g (L ++ [j.rep, (j.repᘁ : C)])) i f) =
      f ≫ (pairToFront k C g L i.rep).hom ≫
      (biproduct.ι (fun j : S => j.rep ⊗ (j.repᘁ : C)) i ▷ word (List.replicate g H ++ L)) ≫
      (exposeHandle k C g L).inv := by
  simp only [handleSewing, LinearEquiv.trans_apply, DirectSum.coe_congrLinearEquiv,
    DirectSum.lmap_lof, LinearEquiv.coe_coe, DirectSum.linearEquivFunOnFintype_lof,
    Linear.homCongr_apply, Iso.refl_inv, Category.id_comp,
    Iso.symm_hom]
  rw [← Category.assoc f, ← Category.assoc]
  exact congrArg (fun m => m ≫ (exposeHandle k C g L).inv)
    (mappedBiproductComponents_single k (tensorRight (word (List.replicate g H ++ L)))
      (fun j : S => j.rep ⊗ (j.repᘁ : C)) (𝟙_ C) i (f ≫ (pairToFront k C g L i.rep).hom))

/-- The nonseparating dimension recurrence, with the seam labels in dual order. -/
theorem handleSewing_finrank (g : ℕ) (L : List C) :
    Module.finrank k (block k C (g+1) L) =
      ∑ i : S, Module.finrank k (block k C g (L ++ [i.rep, (i.repᘁ : C)])) := by
  rw [← (handleSewing k C g L).finrank_eq]
  exact Module.finrank_directSum k _

end ModularFunctor
end CatLib
