/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:47:36 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Braid.BraidedEvaluation
public import CatLib.CategoryTheory.Monoidal.Braid.Generation

/-! # Extending one arrow to components at all strand counts

A map on one strand uniquely determines a family compatible with
concatenation, even for functors whose values are only isomorphic to
tensor powers.
-/

@[expose] public section
noncomputable section
namespace CatLib.Braid
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.Monoidal
open Functor.OplaxMonoidal (η δ)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {F G : Braid ⥤ C} [F.Monoidal] [G.Monoidal]

omit [MonoidalCategory C] [F.Monoidal] [G.Monoidal] in
/-- A family is automatically natural on the identity braid between
propositionally equal strand counts. -/
theorem straight (t : ∀ A, F.obj A ⟶ G.obj A) {A B : Braid} (h : A = B) :
    F.map (eqToHom h) ≫ t B = t A ≫ G.map (eqToHom h) := by
  subst B
  simp

/-- The tensor condition on a single pair. -/
def Compatible (t : ∀ A, F.obj A ⟶ G.obj A) (A B : Braid) : Prop :=
  μ F A B ≫ t (A ⊗ B) = (t A ⊗ₘ t B) ≫ μ G A B

variable {t : ∀ A, F.obj A ⟶ G.obj A}

theorem compatible_left (u : ε F ≫ t (𝟙_ Braid) = ε G) (A : Braid) : Compatible t (𝟙_ Braid) A := by
  have e : F.map (λ_ A).hom ≫ t A = t _ ≫ G.map (λ_ A).hom :=
    straight t (Braid.ext (Nat.zero_add _))
  unfold Compatible
  apply (cancel_epi (ε F ▷ F.obj A)).mp
  apply (cancel_mono (G.map (λ_ A).hom)).mp
  rw [Category.assoc, Category.assoc, Category.assoc, ← e, ← left_unitality_assoc, Category.assoc,
    ← Category.assoc (ε F ▷ _), whiskerRight_comp_tensorHom, u,
    ε_tensorHom_comp_μ_assoc, ← G.map_comp, Iso.inv_hom_id, G.map_id, Category.comp_id,
    leftUnitor_naturality]

theorem compatible_right (u : ε F ≫ t (𝟙_ Braid) = ε G) (A : Braid) : Compatible t A (𝟙_ Braid) := by
  have e : F.map (ρ_ A).hom ≫ t A = t _ ≫ G.map (ρ_ A).hom := straight t rfl
  unfold Compatible
  apply (cancel_epi (F.obj A ◁ ε F)).mp
  apply (cancel_mono (G.map (ρ_ A).hom)).mp
  rw [Category.assoc, Category.assoc, Category.assoc, ← e, ← right_unitality_assoc, Category.assoc,
    ← Category.assoc (F.obj A ◁ _), whiskerLeft_comp_tensorHom, u,
    tensorHom_ε_comp_μ_assoc, ← G.map_comp, Iso.inv_hom_id, G.map_id, Category.comp_id,
    rightUnitor_naturality]

theorem Compatible.next {A B D : Braid} (h : Compatible t A B) (k : Compatible t B D)
    (l : Compatible t (A ⊗ B) D) : Compatible t A (B ⊗ D) := by
  have e : F.map (α_ A B D).hom ≫ t _ = t _ ≫ G.map (α_ A B D).hom :=
    straight t (Braid.ext (Nat.add_assoc _ _ _))
  unfold Compatible at *
  apply (cancel_epi (F.obj A ◁ μ F B D)).mp
  apply (cancel_epi (α_ (F.obj A) (F.obj B) (F.obj D)).hom).mp
  rw [← associativity_assoc, e, ← Category.assoc (μ F _ D), l, Category.assoc,
    ← Category.assoc (μ F A B ▷ _), whiskerRight_comp_tensorHom, h,
    ← tensorHom_comp_whiskerRight, Category.assoc, associativity, associator_naturality_assoc,
    ← Category.assoc (F.obj A ◁ _), whiskerLeft_comp_tensorHom, k,
    ← tensorHom_comp_whiskerLeft, Category.assoc]

variable (f : F.obj strand ⟶ G.obj strand)

/-- Recursion in the number of strands, with no choice of decomposition. -/
def component : (n : ℕ) → F.obj ⟨n⟩ ⟶ G.obj ⟨n⟩
  | 0 => η F ≫ ε G
  | n+1 => δ F ⟨n⟩ strand ≫ (component n ⊗ₘ f) ≫ μ G ⟨n⟩ strand

def components (A : Braid) : F.obj A ⟶ G.obj A := component f A.size

theorem components_unit : ε F ≫ components f (𝟙_ Braid) = ε G := by
  change ε F ≫ η F ≫ ε G = ε G
  rw [ε_η_assoc]

theorem components_succ (A : Braid) :
    μ F A strand ≫ components f (A ⊗ strand) =
      (components f A ⊗ₘ f) ≫ μ G A strand := by
  change μ F A strand ≫ δ F A strand ≫ _ ≫ _ = _
  rw [μ_δ_assoc]
  rfl

@[simp] theorem components_strand : components f strand = f := by
  apply (cancel_epi (μ F (𝟙_ Braid) strand)).mp
  have e := components_succ f (𝟙_ Braid)
  change μ F (𝟙_ Braid) strand ≫ components f strand = _ at e
  -- At one strand the recursive definition uses the prescribed arrow.
  apply (cancel_epi (ε F ▷ F.obj strand)).mp
  rw [e, ← Category.assoc, whiskerRight_comp_tensorHom, components_unit]
  have hF : ε F ▷ F.obj strand ≫ μ F (𝟙_ Braid) strand = (λ_ (F.obj strand)).hom := by
    rw [left_unitality F, show (λ_ strand).hom = 𝟙 strand from rfl]
    erw [F.map_id, Category.comp_id]
  rw [← Category.assoc, hF, ε_tensorHom_comp_μ, show (λ_ strand).inv = 𝟙 strand from rfl]
  erw [G.map_id, Category.comp_id, leftUnitor_naturality]

theorem components_tensor (A B : Braid) : Compatible (components f) A B := by
  obtain ⟨n⟩ := B
  induction n with
  | zero => exact compatible_right (components_unit f) A
  | succ n ih =>
    have aux (D : Braid) : Compatible (components f) D strand := by
      unfold Compatible
      rw [components_strand]
      exact components_succ f D
    exact ih.next (aux ⟨n⟩) (aux _)

end CatLib.Braid
