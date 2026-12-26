/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.Infinity.RightAnodyne
public import CatLib.HigherCategory.SimplicialSet.JoyalHorn.Dual
public import Mathlib.AlgebraicTopology.Quasicategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

@[expose] public section
/-! # Extending maps from `(Λ[1, 1] ⊗ X) ∪ (Δ[1] ⊗ A)` into a quasicategory -/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed

namespace SSet.EdgeExtension

open InfinityCat (boundaryVertex hornOneVertex horn_one_one_ι)

variable {X : SSet.{u}} {A : X.Subcomplex}

open relativeCellComplexOfMono in
/-- A lifting problem along the inclusion of a subcomplex with all vertices has a solution when
every problem on the boundary of a nondegenerate simplex outside it, with the vertices
prescribed by the subcomplex, has one. -/
theorem exists_lift_of_boundaries {E S : SSet.{u}} (p : E ⟶ S)
    (hA : ∀ w : X _⦋0⦌, w ∈ A.obj (op ⦋0⦌)) (f : (A : SSet.{u}) ⟶ E) (v : X ⟶ S)
    (hfv : f ≫ p = A.ι ≫ v)
    (hfill : ∀ (n : ℕ) (b : X _⦋n + 1⦌), b ∈ X.nonDegenerate (n + 1) →
      b ∉ A.obj (op ⦋n + 1⦌) → ∀ a : (∂Δ[n + 1] : SSet.{u}) ⟶ E,
        a ≫ p = ∂Δ[n + 1].ι ≫ yonedaEquiv.symm b ≫ v →
        (∀ i : Fin (n + 2), a.app _ (boundaryVertex n i) =
          f.app _ ⟨X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i).op b, hA _⟩) →
        ∃ τ : Δ[n + 1] ⟶ E, ∂Δ[n + 1].ι ≫ τ = a ∧ τ ≫ p = yonedaEquiv.symm b ≫ v) :
    ∃ F : X ⟶ E, A.ι ≫ F = f ∧ F ≫ p = v := by
  classical
  have hle : ∀ d, A ≤ skeletonOfMono A.ι d := fun d m b hb ↦
    (skeletonOfMono A.ι).monotone (Nat.zero_le d) m
      (by
        rw [skeletonOfMono_zero]
        exact ⟨⟨b, hb⟩, rfl⟩)
  have step : ∀ (d : ℕ) (g : (skeletonOfMono A.ι d : SSet.{u}) ⟶ E),
      Subcomplex.homOfLE (hle d) ≫ g = f → g ≫ p = (skeletonOfMono A.ι d).ι ≫ v →
        ∃ g' : (skeletonOfMono A.ι (d + 1) : SSet.{u}) ⟶ E, r A.ι d ≫ g' = g ∧
          g' ≫ p = (skeletonOfMono A.ι (d + 1)).ι ≫ v := by
    intro d g hg hgv
    have key : ∀ c : Cell A.ι d, ∃ τ : Δ[d] ⟶ E,
        ∂Δ[d].ι ≫ τ = c.ιSigmaBoundary ≫ t A.ι d ≫ g ∧ τ ≫ p = c.map ≫ v := by
      intro c
      obtain _ | n := d
      · exact absurd ⟨⟨c.simplex, hA _⟩, rfl⟩ c.notMem
      have hc : c.simplex ∉ A.obj (op ⦋n + 1⦌) := fun h ↦ c.notMem ⟨⟨c.simplex, h⟩, rfl⟩
      refine hfill n c.simplex c.nonDegenerate hc _ ?_ ?_
      · rw [Category.assoc, Category.assoc, hgv, Cell.ι_t_ι_eq_ι_l_b_ι_assoc]
        exact congrArg (fun φ => ∂Δ[n + 1].ι ≫ φ ≫ v) c.ι_b_ι
      · intro i
        have hv : (c.ιSigmaBoundary ≫ t A.ι (n + 1)).app _ (boundaryVertex n i) =
            (Subcomplex.homOfLE (hle (n + 1))).app _
              ⟨X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i).op c.simplex, hA _⟩ := by
          apply Subtype.ext
          have h := congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ X ↦
            φ.app (op ⦋0⦌) (boundaryVertex n i)) c.ι_t_ι_eq_ι_l_b_ι
          refine h.trans ?_
          rw [Cell.ι_b_ι]
          rfl
        exact (congrArg (g.app _) hv).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hg _)
            ⟨X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i).op c.simplex, hA _⟩)
    choose τ hτ₁ hτ₂ using key
    have hw : t A.ι d ≫ g = l A.ι d ≫ Limits.Sigma.desc τ :=
      Limits.Sigma.hom_ext _ _ fun c ↦ by
        rw [Cell.ι_l_assoc, Limits.Sigma.ι_desc, hτ₁ c]
    refine ⟨(isPushout A.ι d).desc g (Limits.Sigma.desc τ) hw,
      (isPushout A.ι d).inl_desc _ _ _, (isPushout A.ι d).hom_ext ?_ ?_⟩
    · rw [(isPushout A.ι d).inl_desc_assoc, hgv]
      rfl
    · rw [(isPushout A.ι d).inr_desc_assoc]
      refine Limits.Sigma.hom_ext _ _ fun c ↦ ?_
      rw [Limits.Sigma.ι_desc_assoc, hτ₂ c]
      exact (congrArg (· ≫ v) c.ι_b_ι).symm.trans (by simp only [Category.assoc])
  let G : ∀ d, {g : (skeletonOfMono A.ι d : SSet.{u}) ⟶ E //
      Subcomplex.homOfLE (hle d) ≫ g = f ∧ g ≫ p = (skeletonOfMono A.ι d).ι ≫ v} :=
    Nat.rec ⟨Subcomplex.homOfLE (show skeletonOfMono A.ι 0 ≤ A by
        rw [skeletonOfMono_zero]
        rintro m _ ⟨a, rfl⟩
        exact a.2) ≫ f, rfl, by rw [Category.assoc, hfv]; rfl⟩
      fun d g ↦ ⟨(step d g.1 g.2.1 g.2.2).choose, by
        refine (?_ : _ = _).trans g.2.1
        exact congrArg (Subcomplex.homOfLE (hle d) ≫ ·) (step d g.1 g.2.1 g.2.2).choose_spec.1,
        (step d g.1 g.2.1 g.2.2).choose_spec.2⟩
  have hsucc : ∀ d, r A.ι d ≫ (G (d + 1)).1 = (G d).1 := fun d ↦
    (step d (G d).1 (G d).2.1 (G d).2.2).choose_spec.1
  have hmono : ∀ (d e : ℕ) (h : d ≤ e),
      Subcomplex.homOfLE ((skeletonOfMono A.ι).monotone h) ≫ (G e).1 = (G d).1 := by
    intro d e h
    induction e, h using Nat.le_induction with
    | base => rfl
    | succ e h ih =>
      rw [← ih, ← hsucc e]
      rfl
  have hmem : ∀ (m : SimplexCategoryᵒᵖ) (b : X.obj m),
      b ∈ (skeletonOfMono A.ι (m.unop.len + 1)).obj m := fun m b ↦ by
    obtain ⟨⟨k⟩⟩ := m
    exact (skeletonOfMono_obj_eq_top A.ι (Nat.lt_succ_self k)).symm ▸ Set.mem_univ b
  have hkey : ∀ (m : SimplexCategoryᵒᵖ) (d : ℕ) (b : X.obj m)
      (hb : b ∈ (skeletonOfMono A.ι d).obj m),
      (G (m.unop.len + 1)).1.app m ⟨b, hmem m b⟩ = (G d).1.app m ⟨b, hb⟩ := by
    intro m d b hb
    rcases le_total d (m.unop.len + 1) with h | h
    · exact congrArg (fun φ ↦ φ.app m ⟨b, hb⟩) (hmono _ _ h)
    · exact (congrArg (fun φ ↦ φ.app m ⟨b, hmem m b⟩) (hmono _ _ h)).symm
  refine ⟨{ app := fun m ↦ ↾fun b ↦ (G (m.unop.len + 1)).1.app m ⟨b, hmem m b⟩
            naturality := fun m m' θ ↦ ?_ }, ?_, ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun b ↦ ?_
    change (G (m'.unop.len + 1)).1.app m' ⟨X.map θ b, hmem m' _⟩ =
      E.map θ ((G (m.unop.len + 1)).1.app m ⟨b, hmem m b⟩)
    rw [hkey m' (m.unop.len + 1) _ ((skeletonOfMono A.ι _).map θ (hmem m b))]
    exact NatTrans.naturality_apply (G (m.unop.len + 1)).1 θ
      (⟨b, hmem m b⟩ : (skeletonOfMono A.ι (m.unop.len + 1) : SSet.{u}).obj m)
  · ext m a
    exact congrArg (fun φ ↦ φ.app m a) (G (m.unop.len + 1)).2.1
  · ext m a
    exact congrArg (fun φ ↦ φ.app m ⟨a, hmem m a⟩) (G (m.unop.len + 1)).2.2

variable {K : SSet.{u}} [Quasicategory K]

end SSet.EdgeExtension
