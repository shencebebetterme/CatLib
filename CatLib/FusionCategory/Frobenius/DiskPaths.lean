/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:14:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskEndpoints

/-! # One group-theoretic choice of slices for a list of labels -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid FullFiber
open Functor.Monoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

universe u
variable {I : Type u} {K : Type} {D : Type*} [Category.{0} D] [FusionCategory ℂ D]
    {C : Type} [SmallCategory C] [FusionCategory ℂ C]
    (F : I → D) (E : D ≌ C) [BraidedCategory D] [BraidedCategory C] [E.functor.Braided] [E.functor.Linear ℂ]
    (τ : K ≃ I) {n m : ℕ}


open Sphere
variable [Fintype I] [Fintype K] {w : Fin n → I}
    {G : Type} [Group G] (π : stabilizer w →* G)
    (σ : Representation ℂ G (𝟙_ D ⟶ word F w))
    (action : ∀ g v, σ (π g) v = v ≫ coloredMove F w g)
    {r : ℕ} (t : BraidingTwist C) (ht : t.θ.hom.app (⨁ modelColors F E τ) = 𝟙 _)
local notation "Q" => modelColors F E τ

open Boundary

theorem has_word (a : Index K) : ∃ v : Fin a.1 → K, idx v = a := by
  rcases a with ⟨n,c,hc⟩
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hc
  exact ⟨v,rfl⟩

def letters (a : Index K) : Fin a.1 → K := (has_word a).choose

theorem idx_letters (a : Index K) : idx (letters a) = a := (has_word a).choose_spec

theorem content_letters (a : Index K) : content (letters a) = a.2.val :=
  congrArg (fun a : Index K => a.2.val) (idx_letters a)

variable (a b d e : Index K)

abbrev diskLetters := joined (letters a) (letters b) (letters d) (letters e)

omit [Fintype I] in
theorem active_content (h : Active (content w ∘ τ) a b d e) :
    content w ∘ τ = content (letters a) + content (letters b) + content (letters d) + content (letters e) := by
  simp only [content_letters]
  exact h.2.2.2.2

theorem active_order (h : Active (content w ∘ τ) a b d e) :
    Nonempty (Order w (τ ∘ diskLetters a b d e)) :=
  disk_order τ _ _ _ _ (active_content τ a b d e h)

variable (P : Clutching (Ordered r)) (base : Ordered r n →* G)

/-- No categories or linear maps occur in the selection of paths. -/
structure Paths where
  path : ∀ a b d e, Active (content w ∘ τ) a b d e → (Ordered r 4 →* G)
  slice : ∀ a b d e h, Slice P base (path a b d e h)
  order : ∀ a b d e, Active (content w ∘ τ) a b d e → Order w (τ ∘ diskLetters a b d e)
  loops : ∀ a b d e h, Endpoints τ (letters a) (letters b) (letters d) (letters e)
    (order a b d e h) π (path a b d e h)
  cover : ∀ k : Ordered r 4 →* G, Slice P base k →
    ∃ a b d e h, ∃ g : G, ∀ x, g * path a b d e h x = k x * g

variable {P base} (L : Paths τ π P base)

def standardEntry (h : Active (content w ∘ τ) a b d e) :
    Entry Q t (content w ∘ τ) σ (L.path a b d e h) a b d e := by
  have x : Entry Q t (content w ∘ τ) σ (L.path a b d e h)
      (idx (letters a)) (idx (letters b)) (idx (letters d)) (idx (letters e)) :=
    Entry.ofAttachment (attachment F E τ (letters a) (letters b) (letters d)
    (letters e) (L.order a b d e h) π σ action _ t ht (L.loops a b d e h)
    (active_content τ a b d e h))
  rw [idx_letters,idx_letters,idx_letters,idx_letters] at x
  exact x

def fromPaths : Table Q t (content w ∘ τ) σ P base where
  path := L.path
  slice := L.slice
  data := fun a b d e h => standardEntry F E τ π σ action t ht a b d e L h
  cover := L.cover

end CatLib.Frobenius.Disk
