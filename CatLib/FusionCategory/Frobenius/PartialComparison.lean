/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 00:52:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SplitComparison

/-! # Comparison through a finite range of degrees

To study one homology group it suffices to control a lift through
the following degree. Past that point projectivity and exactness of
the target supply the rest of the chain map.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild
open CategoryTheory ProjectiveResolution
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] {X Y : C}
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)

/-- Extend prescribed comparison components through degree n+1. -/
theorem extend_comparison (n : ℕ)
    (g : ∀ i, P.complex.X i ⟶ Q.complex.X i)
    (hg : ∀ i ≤ n, g (i+1) ≫ Q.complex.d (i+1) i = P.complex.d (i+1) i ≫ g i) :
    ∃ f : P.complex ⟶ Q.complex, ∀ i ≤ n+1, f.f i = g i := by
  classical
  let f := ChainComplex.mkHom P.complex Q.complex (g 0) (g 1) (hg 0 (Nat.zero_le n))
    (fun i z => if e : g (i+2) ≫ Q.complex.d (i+2) (i+1) =
        P.complex.d (i+2) (i+1) ≫ z.2.1
      then ⟨g (i+2), e⟩
      else liftFSucc P Q i z.1 z.2.1 z.2.2)
  refine ⟨f, ?_⟩
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have e : g (i+2) ≫ Q.complex.d (i+2) (i+1) =
          P.complex.d (i+2) (i+1) ≫ f.f (i+1) := by rw [ih (by omega), hg (i+1) (by omega)]
      unfold f
      rw [ChainComplex.mkHom_f_succ_succ, dite_eq_left e]

/-- If the lift factors in the specified range, its map on homology
factors through the same comparison in degree n. -/
theorem factor_homology {D : Type*} [Category* D] [Abelian D]
    (T : C ⥤ D) [T.Additive] (n : ℕ) {G : ChainComplex C ℕ}
    (j : G ⟶ Q.complex) (f : P.complex ⟶ Q.complex)
    (g : ∀ i, P.complex.X i ⟶ G.X i)
    (hg : ∀ i ≤ n, g (i+1) ≫ G.d (i+1) i = P.complex.d (i+1) i ≫ g i)
    (he : ∀ i ≤ n+1, f.f i = g i ≫ j.f i) :
    let H := T.mapHomologicalComplex (ComplexShape.down ℕ) ⋙
      HomologicalComplex.homologyFunctor D _ n
    ∃ u : H.obj P.complex ⟶ H.obj G, H.map f = u ≫ H.map j := by
  intro H
  let S := HomologicalComplex.shortComplexFunctor C (ComplexShape.down ℕ) n
  let a : S.obj P.complex ⟶ S.obj G := {
    τ₁ := g ((ComplexShape.down ℕ).prev n)
    τ₂ := g n
    τ₃ := g ((ComplexShape.down ℕ).next n)
    comm₁₂ := by
      simp only [S, HomologicalComplex.shortComplexFunctor, HomologicalComplex.shortComplexFunctor']
      rw [ChainComplex.prev]
      exact hg n le_rfl
    comm₂₃ := by
      cases n with
      | zero =>
        simp [S, HomologicalComplex.shortComplexFunctor, HomologicalComplex.shortComplexFunctor']
      | succ n =>
        simp only [S, HomologicalComplex.shortComplexFunctor, HomologicalComplex.shortComplexFunctor']
        rw [ChainComplex.next_nat_succ]
        exact hg n (Nat.le_succ _) }
  have eq : S.map f = a ≫ S.map j := by
    apply ShortComplex.hom_ext
    · exact he _ (by simp)
    · exact he _ (by omega)
    · exact he _ (by cases n <;> simp; omega)
  let E := T.mapShortComplex ⋙ ShortComplex.homologyFunctor D
  exact ⟨E.map a, show E.map (S.map f) = E.map a ≫ E.map (S.map j) by rw [eq, E.map_comp]⟩

end CatLib.Frobenius.Hochschild
