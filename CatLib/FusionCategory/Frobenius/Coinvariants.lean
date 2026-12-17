/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:46:26 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.ArtinBraid
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Braid coinvariants in one total degree

For §2 of Hexagon 2612.01644v2, construct the quotient of a tensor power by
all Artin braids in a braided abelian monoidal category. Only finitely many
relations are needed. Right duality lets us append one factor to the quotient.
This construction concerns total degrees only.
-/

@[expose] public section
noncomputable section

namespace CatLib.Frobenius.BraidCoinvariants

open CategoryTheory MonoidalCategory Limits ArtinBraid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] (X : C)

/-- The tensor word with an initial tensor unit, parenthesized to the left. -/
abbrev word (n : ℕ) := InvolutiveCrossing.power (tensorRight X) (𝟙_ C) n

/-- The action of an arbitrary braid on a word. -/
abbrev move {n : ℕ} (b : GroupOn n) : word X n ⟶ word X n :=
  (action X (𝟙_ C) n b).asIso.hom

/-- Invariance under each positive crossing suffices for all braids. -/
theorem invariant_of_generators {n : ℕ} {Y : C} (f : word X n ⟶ Y)
    (h : ∀ i, move X (generator n i) ≫ f = f) (b : GroupOn n) :
    move X b ≫ f = f := by
  have hb : b ∈ Subgroup.closure (Set.range (generator n)) := by
    rw [generator, PresentedGroup.closure_range_of]
    trivial
  induction hb using Subgroup.closure_induction with
  | mem _ hi =>
    obtain ⟨i, rfl⟩ := hi
    exact h i
  | one => simp only [move, map_one, Aut.one_asIso, Iso.refl_hom, Category.id_comp]
  | mul a b _ _ ha hb =>
    unfold move at *
    rw [map_mul, Aut.mul_asIso, Iso.trans_hom, Category.assoc, ha, hb]
  | inv a _ ha =>
    unfold move at *
    apply (cancel_epi (action X (𝟙_ C) n a).asIso.hom).mp
    rw [map_inv, Aut.inv_asIso, Iso.symm_hom, Iso.hom_inv_id_assoc, ha]

variable [Abelian C]
attribute [local instance] Abelian.hasFiniteBiproducts

/-- One generator difference per adjacent pair. -/
def relations (n : ℕ) : (⨁ fun _ : Fin (n - 1) => word X n) ⟶ word X n :=
  biproduct.desc (f := fun _ : Fin (n - 1) => word X n)
    (fun i => move X (generator n i) - 𝟙 _)

theorem relations_comp_eq_zero_iff {n : ℕ} {Y : C} (f : word X n ⟶ Y) :
    relations X n ≫ f = 0 ↔ ∀ i, move X (generator n i) ≫ f = f := by
  constructor
  · intro h i
    have hi := congrArg (fun t => biproduct.ι (fun _ : Fin (n - 1) => word X n) i ≫ t) h
    simpa only [relations, biproduct.ι_desc_assoc, Preadditive.sub_comp, Category.id_comp,
      comp_zero, sub_eq_zero] using hi
  · intro h
    apply biproduct.hom_ext'
    intro i
    simp only [relations, biproduct.ι_desc_assoc, Preadditive.sub_comp, Category.id_comp,
      comp_zero, h, sub_self]

/-- The object of braid coinvariants in total degree `n`. -/
def obj (n : ℕ) : C := cokernel (relations X n)

/-- The quotient map onto the braid coinvariants. -/
def π (n : ℕ) : word X n ⟶ obj X n := cokernel.π (relations X n)

instance epi_π (n : ℕ) : Epi (π X n) := inferInstanceAs (Epi (cokernel.π (relations X n)))

@[reassoc (attr := simp)]
theorem move_π {n : ℕ} (b : GroupOn n) : move X b ≫ π X n = π X n :=
  invariant_of_generators X _ ((relations_comp_eq_zero_iff X _).mp (cokernel.condition _)) b

/-- Descend a morphism which coequalizes all adjacent crossings with the identity. -/
def desc {n : ℕ} {Y : C} (f : word X n ⟶ Y) (h : ∀ i, move X (generator n i) ≫ f = f) :
    obj X n ⟶ Y := cokernel.desc _ f ((relations_comp_eq_zero_iff X f).mpr h)

@[reassoc (attr := simp)]
theorem π_desc {n : ℕ} {Y : C} (f : word X n ⟶ Y) (h : ∀ i, move X (generator n i) ≫ f = f) :
    π X n ≫ desc X f h = f := cokernel.π_desc ..

/-- The universal property for the full Artin action. -/
theorem existsUnique_iff {n : ℕ} {Y : C} (f : word X n ⟶ Y) :
    (∃! g : obj X n ⟶ Y, π X n ≫ g = f) ↔ ∀ b : GroupOn n, move X b ≫ f = f := by
  constructor
  · rintro ⟨g, rfl, _⟩ b
    rw [move_π_assoc]
  · intro h
    have hg := fun i => h (generator n i)
    exact ⟨desc X f hg, π_desc X f hg,
      fun g he => (cancel_epi (π X n)).mp (he.trans (π_desc X f hg).symm)⟩

/-- In degrees zero and one there are no crossing relations. -/
theorem isIso_π_of_le_one {n : ℕ} (hn : n ≤ 1) : IsIso (π X n) := by
  have h : ∀ i, move X (generator n i) ≫ 𝟙 _ = 𝟙 _ := by
    intro i
    have := i.isLt
    omega
  refine ⟨desc X (𝟙 _) h, π_desc X _ h, ?_⟩
  apply (cancel_epi (π X n)).mp
  rw [π_desc_assoc, Category.id_comp, Category.comp_id]

instance : IsIso (π X 0) := isIso_π_of_le_one X (by decide)
instance : IsIso (π X 1) := isIso_π_of_le_one X (by decide)

/-- The piece of degree one is the generator. -/
def degreeOneIso : obj X 1 ≅ X := (asIso (π X 1)).symm ≪≫ λ_ X

section Append

variable [HasRightDual X]
local notation "adj" => tensorRightAdjunction X (Xᘁ)

theorem invariant_curry (n : ℕ) (i : Fin (n - 1)) :
    move X (generator n i) ≫ (adj).homEquiv (word X n) _ (π X (n + 1)) =
      (adj).homEquiv (word X n) _ (π X (n + 1)) := by
  rw [← Adjunction.homEquiv_naturality_left]
  have h : (tensorRight X).map (move X (generator n i)) =
      move X (generator (n + 1) ⟨i.val + 1, by omega⟩) := by
    unfold move
    rw [action_generator, action_generator]
    rfl
  rw [h, move_π]

/-- Right multiplication by one copy of the generating object. -/
def append (n : ℕ) : obj X n ⊗ X ⟶ obj X (n + 1) :=
  ((adj).homEquiv (obj X n) _).symm
    (desc X ((adj).homEquiv (word X n) _ (π X (n + 1))) (invariant_curry X n))

@[reassoc (attr := simp)]
theorem π_append (n : ℕ) : (π X n ▷ X) ≫ append X n = π X (n + 1) := by
  apply ((adj).homEquiv (word X n) (obj X (n + 1))).injective
  change (adj).homEquiv _ _ ((tensorRight X).map (π X n) ≫ append X n) = _
  rw [Adjunction.homEquiv_naturality_left, append, Equiv.apply_symm_apply, π_desc]

instance epi_append (n : ℕ) : Epi (append X n) := epi_of_epi_fac (π_append X n)

theorem π_append_append (n : ℕ) :
    (tensorRight X).map (π X n ▷ X) ≫ append X n ▷ X ≫ append X (n + 1) = π X (n + 2) := by
  change _ ≫ (tensorRight X).map (append X n) ≫ _ = _
  rw [← Category.assoc, ← Functor.map_comp, π_append]
  exact π_append X (n + 1)

/-- Two successive multiplications coequalize the braiding on the appended factors. -/
theorem append_append_braiding (n : ℕ) :
    (lastCrossing X (obj X n)).hom ≫ append X n ▷ X ≫ append X (n + 1) =
      append X n ▷ X ≫ append X (n + 1) := by
  let := Functor.preservesEpimorphisms_of_adjunction (adj)
  apply (cancel_epi ((tensorRight X).map ((tensorRight X).map (π X n)))).mp
  rw [← Category.assoc, lastCrossing_natural, Category.assoc]
  change (lastCrossing X (word X n)).hom ≫ (tensorRight X).map (π X n ▷ X) ≫ _ =
    (tensorRight X).map (π X n ▷ X) ≫ _
  rw [π_append_append]
  have h := move_π X (generator (n + 2) ⟨0, by omega⟩)
  unfold move at h
  rw [action_generator] at h
  exact h

end Append

end CatLib.Frobenius.BraidCoinvariants
