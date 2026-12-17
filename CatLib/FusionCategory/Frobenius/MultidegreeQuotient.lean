/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:23:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Multidegree

/-!
# A multidegree is the coinvariant quotient of a single colored word

The endpoint action is transitive on words of fixed content. A map on one
word invariant under its color-preserving braids can therefore be transported
to all these words. Its extension by zero is invariant under all disk braids.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid
open CategoryTheory MonoidalCategory Limits ArtinBraid
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} {n : ℕ} {C : Type*} [Category* C] [MonoidalCategory C] [Abelian C]
    [BraidedCategory C] [Fintype I] (F : I → C) [HasBiproduct F]
    {u v w : Fin n → I} {Z : C}

local notation "Q" => (⨁ F)
local notation "B" => BraidCoinvariants.obj Q
local notation "π" => BraidCoinvariants.π Q

omit [Fintype I] in
@[reassoc]
theorem block_incl (b : GroupOn n) (h : v ∘ endpointPerm n b = u) :
    block F u v b ≫ incl F v = incl F u ≫ move F b := by
  rw [block, Category.assoc, Category.assoc, ← selector, move_selector, h, selector,
    Category.assoc (proj F u), incl_proj_assoc]

omit [Fintype I] in
@[reassoc]
theorem block_toQuotient (b : GroupOn n) (h : v ∘ endpointPerm n b = u) :
    block F u v b ≫ toQuotient F v = toQuotient F u := by
  rw [toQuotient, block_incl_assoc F b h, toQuotient]
  exact congrArg (incl F u ≫ ·) (BraidCoinvariants.move_π Q b)

omit [Fintype I] in
@[reassoc]
theorem coloredMove_toQuotient (b : stabilizer w) :
    coloredMove F w b ≫ toQuotient F w = toQuotient F w :=
  block_toQuotient F b.val b.property

private def transport (f : word F w ⟶ Z) (u : Fin n → I) : word F u ⟶ Z :=
  if h : content u = content w then block F u w ((content_eq_iff u w).mp h).choose ≫ f
  else 0

private theorem transport_eq (f : word F w ⟶ Z)
    (hf : ∀ b : stabilizer w, coloredMove F w b ≫ f = f)
    (b : GroupOn n) (h : w ∘ endpointPerm n b = u) :
    transport F f u = block F u w b ≫ f := by
  have hu := (content_eq_iff u w).mpr ⟨b,h⟩
  let a := ((content_eq_iff u w).mp hu).choose
  have ha : w ∘ endpointPerm n a = u := ((content_eq_iff u w).mp hu).choose_spec
  have hs : b * a⁻¹ ∈ stabilizer w := by
    change w ∘ endpointPerm n (b * a⁻¹) = w
    rw [map_mul, map_inv]
    change (w ∘ endpointPerm n b) ∘ ((endpointPerm n a)⁻¹ : Equiv.Perm (Fin n)) = _
    rw [h, ← ha]
    simp [Function.comp_def]
  have he : block F w w (b * a⁻¹) ≫ f = f := hf ⟨_, hs⟩
  have hm := block_mul F u w w (b * a⁻¹) a ha
  rw [inv_mul_cancel_right] at hm
  rw [transport, dite_eq_left hu, hm, Category.assoc, he]

private theorem transport_natural (f : word F w ⟶ Z)
    (hf : ∀ b : stabilizer w, coloredMove F w b ≫ f = f)
    (b : GroupOn n) (h : v ∘ endpointPerm n b = u) :
    block F u v b ≫ transport F f v = transport F f u := by
  by_cases hv : content v = content w
  · obtain ⟨a, ha⟩ := (content_eq_iff v w).mp hv
    have hu : w ∘ endpointPerm n (a * b) = u := by
      rw [map_mul]
      change (w ∘ endpointPerm n a) ∘ endpointPerm n b = u
      rw [ha, h]
    rw [transport_eq F f hf a ha, transport_eq F f hf (a * b) hu,
      block_mul F u v w a b h, Category.assoc]
  · have hu := (content_eq_iff u v).mpr ⟨b,h⟩
    simp [transport, hu, hv]

private def extension (f : word F w ⟶ Z) : ambient F n ⟶ Z :=
  ∑ u : Fin n → I, proj F u ≫ transport F f u

variable [MonoidalPreadditive C]

private theorem incl_extension (f : word F w ⟶ Z) (u : Fin n → I) :
    incl F u ≫ extension F f = transport F f u := by
  rw [extension, Preadditive.comp_sum, Finset.sum_eq_single u]
  · rw [incl_proj_assoc]
  · intro v _ hv
    rw [incl_proj_ne_assoc F (Ne.symm hv), zero_comp]
  · simp

private theorem extension_invariant (f : word F w ⟶ Z)
    (hf : ∀ b : stabilizer w, coloredMove F w b ≫ f = f) (b : GroupOn n) :
    move F b ≫ extension F f = extension F f := by
  apply incl_ext F
  intro u
  let v := u ∘ ((endpointPerm n b)⁻¹ : Equiv.Perm (Fin n))
  have h : v ∘ endpointPerm n b = u := by simp [v, Function.comp_def]
  rw [← block_incl_assoc F b h, incl_extension, incl_extension, transport_natural F f hf b h]

/-- Two maps supported on a single content coincide if they agree on any one
ordering of that content. -/
theorem supported_ext (w : Fin n → I) {g g' : B n ⟶ Z}
    (hg : projector F n (content w) ≫ g = g) (hg' : projector F n (content w) ≫ g' = g')
    (he : toQuotient F w ≫ g = toQuotient F w ≫ g') : g = g' := by
  apply toQuotient_ext
  intro u
  by_cases hu : content u = content w
  · obtain ⟨b, hb⟩ := (content_eq_iff u w).mp hu
    rw [← block_toQuotient F b hb, Category.assoc, Category.assoc, he]
  · rw [← hg, ← hg', toQuotient_projector_assoc, toQuotient_projector_assoc,
      ite_eq_right hu, zero_comp, zero_comp]

/-- Maps from a single word descend uniquely to its content summand if and
only if they are invariant under the stabilizer of that coloring. -/
theorem supported_existsUnique_iff (w : Fin n → I) (f : word F w ⟶ Z) :
    (∃! g : B n ⟶ Z, projector F n (content w) ≫ g = g ∧ toQuotient F w ≫ g = f) ↔
      ∀ b : stabilizer w, coloredMove F w b ≫ f = f := by
  constructor
  · rintro ⟨g, ⟨_, rfl⟩, _⟩ b
    rw [coloredMove_toQuotient_assoc]
  · intro hf
    obtain ⟨g, hg, _⟩ := (BraidCoinvariants.existsUnique_iff Q (extension F f)).mpr
      (extension_invariant F f hf)
    have hgf : toQuotient F w ≫ g = f := by
      rw [toQuotient, Category.assoc, hg, incl_extension, transport_eq F f hf 1 (by simp)]
      exact hf 1
    have hs : projector F n (content w) ≫ g = g := by
      apply toQuotient_ext
      intro u
      rw [toQuotient_projector_assoc]
      split
      · rfl
      · rename_i hu
        rw [zero_comp, toQuotient, Category.assoc, hg, incl_extension]
        simp [transport, hu]
    exact ⟨g, ⟨hs, hgf⟩, fun _ h => supported_ext F w h.1 hs (h.2.trans hgf.symm)⟩

/-- The actual object of content `c` in total degree `n`. -/
abbrev piece (n : ℕ) (c : I → ℕ) := Limits.image (projector F n c)

/-- Projection to one multidegree. -/
abbrev toPiece (n : ℕ) (c : I → ℕ) : B n ⟶ piece F n c :=
  factorThruImage (projector F n c)

/-- Inclusion from one multidegree. -/
abbrev fromPiece (n : ℕ) (c : I → ℕ) : piece F n c ⟶ B n :=
  image.ι (projector F n c)

@[reassoc (attr := simp)]
theorem fromPiece_toPiece (n : ℕ) (c : I → ℕ) :
    fromPiece F n c ≫ toPiece F n c = 𝟙 _ := by
  apply (cancel_epi (toPiece F n c)).mp
  apply (cancel_mono (fromPiece F n c)).mp
  simp only [fromPiece, toPiece, Category.assoc, Category.id_comp, image.fac,
    image.fac_assoc, projector_idempotent]

@[reassoc (attr := simp)]
theorem projector_toPiece (n : ℕ) (c : I → ℕ) :
    projector F n c ≫ toPiece F n c = toPiece F n c := by
  apply (cancel_mono (fromPiece F n c)).mp
  rw [Category.assoc, fromPiece, toPiece, image.fac, projector_idempotent]

/-- Quotient from one representative tensor word of the specified content. -/
def wordQuotient (w : Fin n → I) : word F w ⟶ piece F n (content w) :=
  toQuotient F w ≫ toPiece F n (content w)

instance epi_wordQuotient (w : Fin n → I) : Epi (wordQuotient F w) where
  left_cancellation g g' h := by
    apply (cancel_epi (toPiece F n (content w))).mp
    apply supported_ext F w
    · rw [projector_toPiece_assoc]
    · rw [projector_toPiece_assoc]
    simpa only [wordQuotient, Category.assoc] using h

omit [MonoidalPreadditive C] in
@[reassoc (attr := simp)]
theorem coloredMove_wordQuotient (w : Fin n → I) (b : stabilizer w) :
    coloredMove F w b ≫ wordQuotient F w = wordQuotient F w := by
  rw [wordQuotient, coloredMove_toQuotient_assoc]

/-- The multidegree object satisfies the universal property of coinvariants
for the entire color-preserving braid subgroup on any chosen word. -/
theorem wordQuotient_existsUnique_iff (w : Fin n → I) (f : word F w ⟶ Z) :
    (∃! g : piece F n (content w) ⟶ Z, wordQuotient F w ≫ g = f) ↔
      ∀ b : stabilizer w, coloredMove F w b ≫ f = f := by
  constructor
  · rintro ⟨g, rfl, _⟩ b
    rw [coloredMove_wordQuotient_assoc]
  · intro hf
    obtain ⟨g, ⟨hs, hg⟩, _⟩ := (supported_existsUnique_iff F w f).mpr hf
    have h : wordQuotient F w ≫ fromPiece F n (content w) ≫ g = f := by
      rw [wordQuotient, Category.assoc, fromPiece, toPiece, image.fac_assoc, hs, hg]
    exact ⟨_, h, fun _ he => (cancel_epi (wordQuotient F w)).mp (he.trans h.symm)⟩

@[reassoc]
theorem fromPiece_toPiece_ne (n : ℕ) {c d : I → ℕ} (h : c ≠ d) :
    fromPiece F n c ≫ toPiece F n d = 0 := by
  apply (cancel_epi (toPiece F n c)).mp
  apply (cancel_mono (fromPiece F n d)).mp
  simp only [fromPiece, toPiece, Category.assoc, image.fac, image.fac_assoc,
    projector_orthogonal F n h, comp_zero, zero_comp]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The total quotient is the biproduct of the content pieces. -/
def decomposition (n : ℕ) :
    B n ≅ ⨁ fun c : ↥(contents I n) => piece F n c.val where
  hom := biproduct.lift (fun c => toPiece F n c.val)
  inv := biproduct.desc (fun c => fromPiece F n c.val)
  hom_inv_id := by
    rw [biproduct.lift_desc]
    simp only [toPiece, fromPiece, image.fac]
    exact (Finset.sum_attach (contents I n) (projector F n)).trans (sum_projector F n)
  inv_hom_id := by
    apply biproduct.hom_ext'
    intro c
    apply biproduct.hom_ext
    intro d
    rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.comp_id]
    by_cases h : c = d
    · subst d
      rw [fromPiece_toPiece, biproduct.ι_π_self]
    · rw [fromPiece_toPiece_ne F n (fun e => h (Subtype.ext e)), biproduct.ι_π_ne _ h]

end CatLib.Frobenius.ColoredBraid
