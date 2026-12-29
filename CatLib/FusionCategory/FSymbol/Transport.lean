/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:54:13 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.Braided
public import CatLib.FusionCategory.FSymbol.Multiplicity
public import CatLib.FusionCategory.FusionMultiplicity.VertexTransport

/-! # Coefficients under a linear monoidal functor

The transported trivalent bases differ from the chosen ones by units.
Comparison on the two triple trees recovers the gauge on the associator.
The eigenvalue of a self crossing is independent of the vertex basis.
-/

@[expose] public section
noncomputable section
namespace FSymbol.Realization
open CategoryTheory MonoidalCategory CatLib.Recoupling Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {k S : Type*} [Field k] [Fintype S] {N : S → S → S → Prop}
    {C D : Type*} [Category* C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [Category* D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (P : Realization k C N) (Q : Realization k D N)
    (F : C ⥤ D) [F.Additive] (i : ∀ a, F.obj (P.X a) ≅ Q.X a)

include i in
/-- On every nonzero vertex a faithful tensor functor acts by a unit. -/
theorem vertex_units [F.Monoidal] [F.Faithful] :
    ∃ g : S → S → S → kˣ, ∀ a b c, mapVertex F (i a) (i b) (i c) (P.v a b c) =
      (g a b c : k) • Q.v a b c := by
  suffices h : ∀ a b c, ∃ u : kˣ, mapVertex F (i a) (i b) (i c) (P.v a b c) =
      (u : k) • Q.v a b c by
    choose g hg using h
    exact ⟨g,hg⟩
  intro a b c
  by_cases p : N a b c
  · have n := mapVertex_ne_zero F (i a) (i b) (i c) (P.v_ne_zero p)
    have h := Q.eq_coeff_smul_v (mapVertex F (i a) (i b) (i c) (P.v a b c))
    let u := Q.coeff c (mapVertex F (i a) (i b) (i c) (P.v a b c) ≫ Q.w a b c)
    have nz : u ≠ 0 := by
      intro z
      unfold u at z
      rw [z, zero_smul] at h
      exact n h
    exact ⟨Units.mk0 u nz,h⟩
  · exact ⟨1,by simp [mapVertex, P.v_eq_zero _ _ _ p, Q.v_eq_zero _ _ _ p]⟩

section Associator
variable [MonoidalPreadditive C] [MonoidalPreadditive D] [F.Linear k]

/-- Intertwining all trivalent inclusions identifies the two associator
tables. Neither fullness nor essential surjectivity is needed here. -/
theorem fSymbol_eq_of_vertices [F.OplaxMonoidal]
    (h : ∀ a b c, mapVertex F (i a) (i b) (i c) (P.v a b c) = Q.v a b c) :
    P.fSymbol = Q.fSymbol := by
  funext a b c d x y
  by_cases p : N b c y ∧ N a y d
  · have t := congrArg (mapTree F (i a) (i b) (i c) (i d)) (P.assoc_hom a b c d x)
    have right (u : S) := mapTree_right F (i a) (i b) (i c) (i d) (i u)
      (P.v a u d) (P.v b c u)
    rw [mapTree_left _ _ _ _ _ (i x), mapTree_sum] at t
    simp only [right, h] at t
    have e := congrArg (fun f => Q.coeff d (f ≫ Q.X a ◁ Q.w b c y ≫ Q.w a y d)) t
    simp only [Category.assoc, Preadditive.sum_comp, Linear.smul_comp, Q.coeff_sum,
      Q.coeff_smul, Q.coeff_right_right] at e
    rw [Finset.sum_eq_single y] at e
    · rw [ite_eq_left ⟨rfl,p⟩, mul_one] at e
      exact e.symm
    · intro w _ ne
      rw [ite_eq_right (fun z => ne z.1), mul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  · rw [P.fSymbol_supported.eq_zero (fun q => p q.2.2),
      Q.fSymbol_supported.eq_zero (fun q => p q.2.2)]

include i in
/-- The gauge relating two realizations is obtained by transporting
vertices along the functor. -/
theorem exists_gauge [MonoidalLinear k D] [F.Monoidal] [F.Faithful] :
    ∃ g : S → S → S → kˣ, P.fSymbol = FSymbol.gauge g Q.fSymbol := by
  obtain ⟨g,e⟩ := P.vertex_units Q F i
  exact ⟨g,(P.fSymbol_eq_of_vertices (Q.rescale g) F i e).trans (Q.rescale_fSymbol g)⟩

end Associator

section Braiding
variable [BraidedCategory C] [BraidedCategory D] [F.Braided] [F.Linear k] [F.Faithful]

include i in
/-- The R-symbol on a channel of a square is independent of the
identification of that channel. -/
theorem rSymbol_square (a c : S) : P.rSymbol a a c = Q.rSymbol a a c := by
  by_cases p : N a a c
  · let v := mapVertex F (i a) (i a) (i c) (P.v a a c)
    have h := congrArg (mapVertex F (i a) (i a) (i c)) (P.v_braiding a a c)
    have w : v ≫ (β_ _ _).hom = P.rSymbol a a c • v := by
      simpa only [v,mapVertex,F.map_comp,Functor.map_braiding,Category.assoc,
        Functor.Monoidal.μ_δ_assoc, BraidedCategory.braiding_naturality,
        Functor.map_smul, Linear.smul_comp, Linear.comp_smul] using h
    apply smul_left_injective k
      (show v ≠ 0 from mapVertex_ne_zero F (i a) (i a) (i c) (P.v_ne_zero p))
    change P.rSymbol a a c • v = Q.rSymbol a a c • v
    rw [← w, Q.eq_coeff_smul_v v, Linear.smul_comp, Q.v_braiding, smul_comm]
  · rw [P.rSymbol_eq_zero p, Q.rSymbol_eq_zero p]

end Braiding
end FSymbol.Realization
