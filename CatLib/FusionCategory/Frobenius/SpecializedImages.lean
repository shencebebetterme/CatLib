/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:13:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiveVariations
public import CatLib.FusionCategory.Frobenius.NumberFieldVariations
public import CatLib.FusionCategory.Frobenius.NumberFieldPentagon

/-! # Preserving a common image algebra under specialization -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Sphere Hodge Hodge.Weighted groupCohomology Boundary External
variable {n r ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {f : FreePair}
    {D : Pencil.Chart Growth.first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
    {ρ : Representation ℂ (GroupOf r n) V} {τ : Representation ℂ (Ordered r n) V}
    {δ : GroupOf r 4 →ₜ* GroupOf r 4}


namespace Move
open AlgebraicPoints Filter

variable {G : Type} [Group G] {π ψ : Representation ℂ G V} [FiniteDimensional ℂ V]

theorem mem_table {X : End ℂ V} :
    X ∈ Submodule.span ℂ (Set.range π) ↔
      table V X ∈ Submodule.span ℂ (Set.range fun x => table V (π x)) := by
  rw [show (fun x => table V (π x)) = table V ∘ π from rfl,Set.range_comp,
    ← Submodule.map_span]
  exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,e⟩ => table_injective e ▸ h⟩

variable [Group.FG G]

theorem member {g : G} (h : π g ∈ Submodule.span ℂ (Set.range ψ)) :
    ∀ᶠ s in atTop, AlgebraicPoints.action s π g ∈ Submodule.span ℂ (Set.range (AlgebraicPoints.action s ψ)) := by
  have z := (action_tracks π).entries.reindex (fun t : Cells V => (g,t))
  have w := z.columns (A := fun s j => table V (AlgebraicPoints.action s ψ j))
    (action_tracks ψ).entries (mem_table.mp h)
  exact w.mono fun _ a => mem_table.mpr a

theorem preserve_le (h : Submodule.span ℂ (Set.range π) ≤ Submodule.span ℂ (Set.range ψ)) :
    ∀ᶠ s in atTop, Submodule.span ℂ (Set.range (AlgebraicPoints.action s π)) ≤
      Submodule.span ℂ (Set.range (AlgebraicPoints.action s ψ)) := by
  obtain ⟨S,gen,fin⟩ := Monoid.fg_iff.mp (Group.fg_iff_monoid_fg.mp (inferInstance : Group.FG G))
  have := fin.to_subtype
  filter_upwards [eventually_all.mpr fun g : S =>
    member (π := π) (ψ := ψ) (g := g.val) (h (Submodule.subset_span ⟨_,rfl⟩))] with s e
  rw [← Regular.span,← Regular.span]
  change imageAlgebra (AlgebraicPoints.action s π) ≤ imageAlgebra (AlgebraicPoints.action s ψ)
  apply Algebra.adjoin_le
  rintro _ ⟨g,rfl⟩
  change AlgebraicPoints.action s π g ∈ imageAlgebra (AlgebraicPoints.action s ψ)
  have k : g ∈ Submonoid.closure S := by rw [gen]; trivial
  induction k using Submonoid.closure_induction with
  | mem g u =>
    change _ ∈ (imageAlgebra (AlgebraicPoints.action s ψ)).toSubmodule
    rw [Regular.span]
    exact e ⟨g,u⟩
  | one => rw [map_one]; exact one_mem _
  | mul x y _ _ i j => rw [map_mul]; exact mul_mem i j

theorem preserve_span (h : Submodule.span ℂ (Set.range π) = Submodule.span ℂ (Set.range ψ)) :
    ∀ᶠ s in atTop, Submodule.span ℂ (Set.range (AlgebraicPoints.action s π)) =
      Submodule.span ℂ (Set.range (AlgebraicPoints.action s ψ)) := by
  filter_upwards [preserve_le h.le,preserve_le h.ge] with s a b
  exact le_antisymm a b

end Move

end Association

end CatLib.Frobenius.Growth
