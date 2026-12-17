/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:21:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ColoredBraid
public import CatLib.FusionCategory.Frobenius.Coinvariants

/-!
# Multidegrees on the total braid quotient

For a finite family of colors, decompose the tensor power of the biproduct
by the counts of its colors. The Artin action commutes with the content
projections, so these projections descend to the coinvariants of §2.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid
open CategoryTheory MonoidalCategory Limits ArtinBraid
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} {n : ℕ}

/-- The number of occurrences of every color. -/
def content (w : Fin n → I) (i : I) : ℕ := Fintype.card {j // w j = i}

theorem content_comp (w : Fin n → I) (e : Equiv.Perm (Fin n)) :
    content (w ∘ e) = content w := by
  funext i
  exact Fintype.card_congr (Equiv.subtypeEquiv e (fun _ => Iff.rfl))

/-- Equal contents are precisely the orbits of the endpoint action. -/
theorem content_eq_iff (u w : Fin n → I) :
    content u = content w ↔ ∃ b : GroupOn n, w ∘ endpointPerm n b = u := by
  constructor
  · intro h
    let e (i : I) : {j // u j = i} ≃ {j // w j = i} := Fintype.equivOfCardEq (congrFun h i)
    let σ := (Equiv.sigmaFiberEquiv u).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv w))
    obtain ⟨b, hb⟩ := endpointPerm_surjective n σ
    refine ⟨b, ?_⟩
    rw [hb]
    funext i
    exact (e (u i) ⟨i, rfl⟩).property
  · rintro ⟨b, rfl⟩
    exact content_comp _ _

variable {C : Type*} [Category* C] [MonoidalCategory C] [Abelian C]
    [MonoidalPreadditive C] [Fintype I] (F : I → C) [HasBiproduct F]

omit [Fintype I] in
/-- Distinct words give disjoint summands of the ambient power. -/
@[reassoc]
theorem incl_proj_ne {u w : Fin n → I} (h : u ≠ w) : incl F u ≫ proj F w = 0 := by
  induction n with
  | zero => exact (h (Subsingleton.elim _ _)).elim
  | succ n ih =>
    rw [incl, proj, tensorHom_comp_tensorHom]
    by_cases he : u 0 = w 0
    · have ht : u ∘ Fin.succ ≠ w ∘ Fin.succ := by
        intro ht
        apply h
        funext i
        cases i using Fin.cases with
        | zero => exact he
        | succ i => exact congrFun ht i
      rw [ih ht]
      simp
    · rw [biproduct.ι_π_ne F he]
      simp

theorem sum_selector (n : ℕ) : ∑ w : Fin n → I, selector F w = 𝟙 (ambient F n) := by
  induction n with
  | zero => simp [selector, proj, incl]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => I)), Fintype.sum_prod_type]
    have h (i : I) (w : Fin n → I) :
        selector F (Fin.consEquiv (fun _ : Fin (n+1) => I) (i,w)) =
          selector F w ⊗ₘ (biproduct.π F i ≫ biproduct.ι F i) := by
      rw [selector_succ]
      rfl
    change _ = 𝟙 (ambient F n ⊗ ⨁ F)
    rw [← id_tensorHom_id, ← ih, ← biproduct.total, tensor_sum]
    simp only [h, sum_tensor]

/-- Morphisms from the ambient tensor power are determined by their word summands. -/
theorem incl_ext {Z : C} {f g : ambient F n ⟶ Z} (h : ∀ w, incl F w ≫ f = incl F w ≫ g) :
    f = g := by
  have he := congrArg (fun t => t ≫ f) (sum_selector F n)
  have hg := congrArg (fun t => t ≫ g) (sum_selector F n)
  simp only [Preadditive.sum_comp, selector, Category.assoc, Category.id_comp, h] at he hg
  exact he.symm.trans hg

/-- The sum of word selectors with content `c`. -/
def component (n : ℕ) (c : I → ℕ) : ambient F n ⟶ ambient F n :=
  ∑ w : Fin n → I, if content w = c then selector F w else 0

@[reassoc]
theorem incl_component (w : Fin n → I) (c : I → ℕ) :
    incl F w ≫ component F n c = if content w = c then incl F w else 0 := by
  rw [component, Preadditive.comp_sum, Finset.sum_eq_single w]
  · split <;> simp [selector]
  · intro u _ hu
    split
    · rw [selector, incl_proj_ne_assoc F (Ne.symm hu), zero_comp]
    · rw [comp_zero]
  · simp

variable [BraidedCategory C]

omit [MonoidalPreadditive C] in
/-- The braid action preserves the sum over a content. -/
theorem move_component (b : GroupOn n) (c : I → ℕ) :
    move F b ≫ component F n c = component F n c ≫ move F b := by
  rw [component, Preadditive.comp_sum, Preadditive.sum_comp]
  apply Fintype.sum_equiv (Equiv.arrowCongr (endpointPerm n b).symm (Equiv.refl I))
  intro w
  change _ = (if content (w ∘ endpointPerm n b) = c then
    selector F (w ∘ endpointPerm n b) else 0) ≫ _
  rw [content_comp]
  split
  · exact move_selector F b w
  · simp

local notation "Q" => (⨁ F)
local notation "B" => BraidCoinvariants.obj Q
local notation "π" => BraidCoinvariants.π Q

/-- The multidegree projection on the total quotient. -/
def projector (n : ℕ) (c : I → ℕ) : B n ⟶ B n :=
  BraidCoinvariants.desc Q (component F n c ≫ π n) (by
    intro i
    change move F (generator n i) ≫ _ = _
    rw [← Category.assoc, move_component, Category.assoc]
    exact congrArg (component F n c ≫ ·) (BraidCoinvariants.move_π Q _))

omit [MonoidalPreadditive C] in
@[reassoc (attr := simp)]
theorem π_projector (n : ℕ) (c : I → ℕ) :
    π n ≫ projector F n c = component F n c ≫ π n := BraidCoinvariants.π_desc ..

/-- The canonical map of one colored word to the total quotient. -/
def toQuotient (w : Fin n → I) : word F w ⟶ B n := incl F w ≫ π n

@[reassoc]
theorem toQuotient_projector (w : Fin n → I) (c : I → ℕ) :
    toQuotient F w ≫ projector F n c =
      if content w = c then toQuotient F w else 0 := by
  rw [toQuotient, Category.assoc, π_projector, incl_component_assoc]
  split <;> simp

theorem toQuotient_ext {Z : C} {f g : B n ⟶ Z}
    (h : ∀ w, toQuotient F w ≫ f = toQuotient F w ≫ g) : f = g := by
  apply (cancel_epi (π n)).mp
  apply incl_ext F
  simpa only [toQuotient, Category.assoc] using h

@[reassoc (attr := simp)]
theorem projector_idempotent (n : ℕ) (c : I → ℕ) :
    projector F n c ≫ projector F n c = projector F n c := by
  apply toQuotient_ext
  intro w
  rw [toQuotient_projector_assoc]
  split <;> simp [toQuotient_projector, *]

@[reassoc]
theorem projector_orthogonal (n : ℕ) {c d : I → ℕ} (h : c ≠ d) :
    projector F n c ≫ projector F n d = 0 := by
  apply toQuotient_ext
  intro w
  rw [toQuotient_projector_assoc]
  split <;> simp [toQuotient_projector, *]

/-- The finite support of the decomposition at degree `n`. -/
def contents (I : Type*) [Fintype I] (n : ℕ) : Finset (I → ℕ) :=
  Finset.univ.image (content (I := I) (n := n))

theorem sum_projector (n : ℕ) : ∑ c ∈ contents I n, projector F n c = 𝟙 (B n) := by
  apply toQuotient_ext
  intro w
  rw [Preadditive.comp_sum, Category.comp_id]
  simp only [toQuotient_projector]
  exact (Finset.sum_ite_eq_of_mem (contents I n) (content w)
    (fun _ => toQuotient F w) (Finset.mem_image_of_mem _ (Finset.mem_univ w)))

end CatLib.Frobenius.ColoredBraid
