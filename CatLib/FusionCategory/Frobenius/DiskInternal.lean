/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:07:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskRealization

/-! # Endpoint tests for internal motions in disk coordinates -/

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
    {l j k : ℕ} (a : Fin m → K) (b : Fin l → K) (d : Fin j → K) (e : Fin k → K)
    (o : Order w (τ ∘ joined a b d e))
    {G : Type} [Group G] (π : stabilizer w →* G)
    (σ : Representation ℂ G (𝟙_ D ⟶ word F w))
    (action : ∀ g v, σ (π g) v = v ≫ coloredMove F w g)
    {r : ℕ} (f : Ordered r 4 →* G)
local notation "Q" => modelColors F E τ
local notation "z₀" => coordinates F E τ a b d e o
local notation "u₀" => joined a b d e

/-- Two group equations per internal braid, independent of the category. -/
def Disjoint : Prop :=
  ∀ g : stabilizer u₀, g.val ∈ inside a b d e →
    Commute (π (sendBraid τ a b d e o g)) (f (Four.zero r)) ∧
    Commute (π (sendBraid τ a b d e o g)) (f (Four.one r))

omit [Fintype I] [Fintype K] in
theorem Disjoint.commutes (h : Disjoint τ a b d e o π f)
    (g : stabilizer u₀) (hg : g.val ∈ inside a b d e) (x : Ordered r 4) :
    Commute (π (sendBraid τ a b d e o g)) (f x) := by
  have hx : x ∈ Subgroup.closure (insert (Four.zero r) (insert (Four.one r) ∅)) := by
    rw [Four.generate]; trivial
  induction hx using Subgroup.closure_induction with
  | mem _ hv =>
    rcases hv with (rfl|rfl|he)
    · exact (h g hg).1
    · exact (h g hg).2
    · exact he.elim
  | one => rw [map_one]; exact Commute.one_right _
  | mul _ _ _ _ hu hv => rw [map_mul]; exact hu.mul_right hv
  | inv _ _ hu => rw [map_inv]; exact hu.inv_right

include action in
theorem internal_of_disjoint (h : Disjoint τ a b d e o π f) :
    (fourSystem Q a b d e).Internal σ f z₀ := by
  intro s hs
  obtain ⟨g,hg,he⟩ := realizes_four Q a b d e s hs
  refine ⟨π (sendBraid τ a b d e o g),h.commutes _ _ _ _ _ _ _ _ g hg,?_⟩
  intro v
  rw [action]
  exact coordinates_action F E τ a b d e o g s he v

end CatLib.Frobenius.Disk
