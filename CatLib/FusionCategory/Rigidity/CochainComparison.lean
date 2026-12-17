/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:24:57 +08:00
-/
module

public import CatLib.FusionCategory.Rigidity.MultilinearRepresentation
public import CatLib.FusionCategory.Rigidity.CentralCoefficients
public import CatLib.FusionCategory.Rigidity.MultilinearFaces

/-!
# Comparing the central resolution with the Davydov–Yetter differential

After the final end factor is projected away, the first insertion gives the
left crossing, and every other insertion contributes one of the remaining
faces. Thus the cochain isomorphism intertwines the actual alternating sums,
including the terms at degree zero.

See Faitg, Gainutdinov and Schweigert, *Davydov–Yetter cohomology and
relative homological algebra*, §4.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Multilinear
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
    (A B : RelativeCenter F) {n : ℕ}

local notation "T" => Cobar.term (step k F) B
local notation "d" => Cobar.d B (point k F)

/-- Drop the outer coinduction and insert the empty left parameter. -/
def underlying (f : A ⟶ T (n+1)) : A.1 ⟶ (𝟙_ D) ⊗ (T n).1 :=
  (f.f ≫ (T n).1 ◁ projection k F ≫ (ρ_ (T n).1).hom) ≫ (λ_ _).inv

omit [Linear k D] [MonoidalLinear k D] in
/-- The augmented cobar contraction separates the leading face from the tail. -/
theorem underlying_d (f : A ⟶ T (n+1)) :
    underlying k F A B (n := n+1) (f ≫ d (n+1)) =
      (f.f ≫ (λ_ _).inv) - underlying k F A B f ≫ (𝟙_ D) ◁ (d n).f := by
  have h : (((T n).1 ◁ projection k F ≫ (ρ_ (T n).1).hom) ≫ (d n).f :
      (T (n+1)).1 ⟶ (T (n+1)).1) +
      ((d (n+1)).f ≫ (T (n+1)).1 ◁ projection k F ≫ (ρ_ (T (n+1)).1).hom) =
        𝟙 (T (n+1)).1 := (forgetSplitting k F).contract B n
  apply eq_sub_of_add_eq'
  unfold underlying
  change _ + (((f.f ≫ (d (n+1)).f) ≫ _) ≫ _) = _
  rw [Category.assoc _ (λ_ _).inv, ← leftUnitor_inv_naturality, ← Category.assoc,
    ← Preadditive.add_comp, Category.assoc f.f, Category.assoc f.f, ← Preadditive.comp_add,
    h, Category.comp_id]

omit [Linear k D] [MonoidalLinear k D] [Preadditive D] [MonoidalPreadditive D] in
/-- Evaluating the unprojected map gives the leftmost coface. -/
theorem expand_first (f : A ⟶ T (n+1)) (X : C) :
    expand k F B (n := n) (oneStep k F B (n := n) (f.f ≫ (λ_ _).inv) X) =
      prepend (F.obj X) (A.2.β X).hom ((ρ_ (F.obj X)).hom ≫ (λ_ (F.obj X)).inv)
        (expand k F B (underlying k F A B f)) := by
  rw [← expand_prepend]
  exact congrArg (expand k F B (n := n)) (peel_central k F (Q := T n) f X)

variable [F.Additive] [F.Linear k] [∀ X Y : D, Module.Finite k (X ⟶ Y)] [HasRightDual B]

/-- In each degree relative central maps are precisely multilinear natural families. -/
def comparison (n : ℕ) :
    (A ⟶ T (n+1)) ≃ₗ[k] cochains F n A.1 (𝟙_ D) B.1 k := by
  let := termRightDual k F B n
  exact (centralCoefficientEquiv k F A (T n)).trans <|
    (Linear.homCongr k (Iso.refl A.1) (λ_ (T n).1).symm).trans <|
      expandEquiv k F B n A.1 (𝟙_ D)

theorem comparison_apply (f : A ⟶ T (n+1)) :
    (comparison k F A B n f).val = expand k F B (underlying k F A B f) := by
  let := termRightDual k F B n
  simp only [comparison, LinearEquiv.trans_apply, Linear.homCongr_apply,
    Iso.refl_inv, Category.id_comp, Iso.symm_hom, centralCoefficientEquiv_apply]
  rfl

/-- **Cochain comparison**. The relative cobar differential is carried to the
ordinary alternating sum of the two outer faces and all adjacent products. -/
theorem comparison_d (f : A ⟶ T (n+1)) :
    (comparison k F A B (n+1) (f ≫ d (n+1))).val =
      differential A B (comparison k F A B n f).val := by
  rw [comparison_apply, comparison_apply, underlying_d, expand_sub, expand_remaining]
  funext w
  exact congrArg (fun z => z - remaining B (expand k F B (underlying k F A B f)) w)
    (congrFun (expand_first k F A B f w.1) w.2)

/-- The explicit alternating sum of a natural family is natural. -/
theorem natural_differential {t : Family F n A.1 (𝟙_ D) B.1} (h : Natural t) :
    Natural (differential A B t) := by
  obtain ⟨f, hf⟩ := (comparison k F A B n).surjective ⟨t, h⟩
  have e := comparison_d k F A B f
  rw [hf] at e
  change Natural (differential A B (⟨t, h⟩ : cochains F n A.1 (𝟙_ D) B.1 k).val)
  rw [← e]
  exact Subtype.property _

/-- Cancellation of the conventional cochain differential, including degree zero. -/
theorem differential_sq {t : Family F n A.1 (𝟙_ D) B.1} (h : Natural t) :
    differential A B (differential A B t) = 0 := by
  obtain ⟨f, hf⟩ := (comparison k F A B n).surjective ⟨t, h⟩
  have ht : t = (comparison k F A B n f).val := (congrArg Subtype.val hf).symm
  rw [ht, ← comparison_d, ← comparison_d, Category.assoc, Cobar.d_comp_d, comp_zero, map_zero]
  rfl

end CatLib.DavydovYetter.Multilinear
