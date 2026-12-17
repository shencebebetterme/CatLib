/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:43:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ProductSlices

/-! # From four-valent slices to the colored group

An ordered tree slice is obtained by successively clutching two
spheres and fixing either factor. The two geometric inputs here are
detection on the full boundary and semisimplicity on the products.
The proof combines the slices, terminates at three or four marks
and descends from the ordered cover.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Boundary
open groupCohomology
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {G H K : Type} [Group G] [Group H] [Group K]
    {A : Rep.{0} ℂ G}

variable {Γ : ℕ → Type} [∀ m, Group (Γ m)] {n : ℕ}

/-- A family of clutching homomorphisms for ordered spheres. -/
structure Clutching (Γ : ℕ → Type) [∀ m, Group (Γ m)] where
  maps : ∀ s a c, Set (Γ a × Γ c →* Γ s)
  sizes : ∀ {s a c f}, f ∈ maps s a c → 3 ≤ a ∧ 3 ≤ c ∧ a+c = s+2

variable (D : Clutching Γ) (base : Γ n →* G)

/-- The map from the one moving factor of a tree to the original group. -/
inductive Slice : ∀ {m}, (Γ m →* G) → Prop
  | root : Slice base
  | left {s a c} {f : Γ s →* G} {g : Γ a × Γ c →* Γ s}
      (t : Slice f) (h : g ∈ D.maps s a c) :
      Slice ((f.comp g).comp (MonoidHom.inl _ _))
  | right {s a c} {f : Γ s →* G} {g : Γ a × Γ c →* Γ s}
      (t : Slice f) (h : g ∈ D.maps s a c) :
      Slice ((f.comp g).comp (MonoidHom.inr _ _))

/-- The hypotheses needed of each pulled-back local system. The boundary
condition is stated on the products covering its normalized components. -/
structure Detects (A : Rep.{0} ℂ G) : Prop where
  products : ∀ {s} {f : Γ s →* G}, Slice D base f →
    ∀ {a c} {g : Γ a × Γ c →* Γ s}, g ∈ D.maps s a c →
      (pull A (f.comp g)).ρ.IsSemisimpleRepresentation
  boundary : ∀ {s} {f : Γ s →* G}, 5 ≤ s → Slice D base f →
    ∀ b : cocycles₁ (pull A f),
      (∀ {a c} (g : Γ a × Γ c →* Γ s), g ∈ D.maps s a c → TrivialAlong b g) →
        H1π (pull A f) b = 0

theorem ordered [Finite (Γ 3)] (hn : 3 ≤ n) (d : Detects D base A) (b : cocycles₁ A)
    (four : ∀ f : Γ 4 →* G, Slice D base f → TrivialAlong b f) :
    TrivialAlong b base := by
  suffices ∀ s, 3 ≤ s → ∀ f : Γ s →* G, Slice D base f → TrivialAlong b f from
    this n hn base .root
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs f hf
    by_cases e : s = 3
    · subst s
      exact (trivialAlong_iff b f).mpr (finite_vanishing _)
    by_cases l : s = 4
    · subst s
      exact four f hf
    apply (trivialAlong_iff b f).mpr
    apply d.boundary (by omega) hf
    intro a c g hg
    obtain ⟨ha,hc,hsize⟩ := D.sizes hg
    apply (restrict_comp b f g).mpr
    exact product_slices b (f.comp g) (d.products hf hg)
      (ih a (by omega) ha _ (hf.left hg)) (ih c (by omega) hc _ (hf.right hg))

/-- The ordered group maps onto the kernel of a finite permutation
quotient. A surjection suffices, so a choice of base-point lift is harmless. -/
theorem colored [Finite (Γ 3)] [Finite H] (hn : 3 ≤ n)
    (q : G →* H) (cover : q.ker ≤ base.range)
    (d : Detects D base A) (b : cocycles₁ A)
    (four : ∀ f : Γ 4 →* G, Slice D base f → TrivialAlong b f) :
    H1π A b = 0 := by
  obtain ⟨x,hx⟩ := ordered D base hn d b four
  apply finite_restriction b q
  refine ⟨x,?_⟩
  rintro ⟨g,hg⟩
  obtain ⟨a,rfl⟩ := cover hg
  exact hx a

end CatLib.Frobenius.Boundary
