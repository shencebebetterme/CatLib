/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 00:53:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PartialComparison

/-! # Clearing denominators in a finite segment of a resolution

A cycle in a comparison complex may lift only after multiplication by
a denominator. At the next step multiply the preceding components by
the same denominator, preserving all existing chain identities. Then
use exactness of the target resolution beyond the desired range.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild
open CategoryTheory ProjectiveResolution Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {C : Type*} [Category* C] [Abelian C] {X U : C}
    {S : Type*} (σ : S → (𝟭 C ⟶ 𝟭 C))
    (P : ProjectiveResolution X) (G : ChainComplex C ℕ) (ε : G.X 0 ⟶ U)

/-- The maps on which local exactness is tested have just one source
in each degree, the following term of the finite resolution. -/
structure LocalExactFor : Prop where
  zero : ∀ x : P.complex.X 1 ⟶ G.X 0, x ≫ ε = 0 →
    ∃ (s : S) (y : P.complex.X 1 ⟶ G.X 1), y ≫ G.d 1 0 = x ≫ (σ s).app _
  succ : ∀ i (x : P.complex.X (i+2) ⟶ G.X (i+1)), x ≫ G.d (i+1) i = 0 →
    ∃ (s : S) (y : P.complex.X (i+2) ⟶ G.X (i+2)),
      y ≫ G.d (i+2) (i+1) = x ≫ (σ s).app _

variable [Monoid S] (hone : ∀ Z, (σ 1).app Z = 𝟙 Z)
    (hmul : ∀ s t Z, (σ (s*t)).app Z = (σ s).app Z ≫ (σ t).app Z)
    [Epi ε] (ex : LocalExactFor σ P G ε)

omit [Abelian C] [Monoid S] in
theorem scalar_natural {A B : C} (f : A ⟶ B) (s : S) :
    (σ s).app A ≫ f = f ≫ (σ s).app B := ((σ s).naturality f).symm

include hone hmul ex in
/-- A partial lift with one denominator for the entire range. -/
theorem clear_segment (v : X ⟶ U) (n : ℕ) :
    ∃ (s : S) (g : ∀ i, P.complex.X i ⟶ G.X i),
      g 0 ≫ ε = P.π.f 0 ≫ v ≫ (σ s).app U ∧
      ∀ i < n, g (i+1) ≫ G.d (i+1) i = P.complex.d (i+1) i ≫ g i := by
  classical
  induction n with
  | zero =>
    let f := Projective.factorThru (P.π.f 0 ≫ v) ε
    let g : ∀ i, P.complex.X i ⟶ G.X i := Function.update (fun _ => 0) 0 f
    refine ⟨1,g,?_,by omega⟩
    rw [show g 0 = f from Function.update_self .., hone, Category.comp_id]
    exact Projective.factorThru_comp _ _
  | succ n ih =>
    obtain ⟨s,g,hg,h⟩ := ih
    have step : ∃ (t : S) (y : P.complex.X (n+1) ⟶ G.X (n+1)),
        y ≫ G.d (n+1) n = (P.complex.d (n+1) n ≫ g n) ≫ (σ t).app _ := by
      cases n with
      | zero =>
        apply ex.zero
        rw [Category.assoc, hg, ← Category.assoc, P.complex_d_comp_π_f_zero, zero_comp]
      | succ n =>
        apply ex.succ n
        rw [Category.assoc, h n (by omega), ← Category.assoc,
          P.complex.d_comp_d, zero_comp]
    obtain ⟨t,y,hy⟩ := step
    let a := fun i => g i ≫ (σ t).app (G.X i)
    let b := Function.update a (n+1) y
    have hb (i) (hi : i ≤ n) : b i = g i ≫ (σ t).app _ :=
      Function.update_of_ne (by omega : i ≠ n+1) _ _
    refine ⟨s*t,b,?_,?_⟩
    · rw [hb 0 (Nat.zero_le _), Category.assoc, scalar_natural σ _ t, ← Category.assoc,
        hg, hmul, Category.assoc, Category.assoc]
    · intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
      · rw [hb i le_rfl, show b (i+1) = y from Function.update_self .., hy, Category.assoc]
      · rw [hb (i+1) hl, hb i hl.le, Category.assoc, scalar_natural σ _ t, ← Category.assoc,
          h i hl, Category.assoc]

variable (Q : ProjectiveResolution X) (j : G ⟶ Q.complex)
    (μ : U ⟶ X) (hj : j.f 0 ≫ Q.π.f 0 = ε ≫ μ)
    (split : ∃ (s : S) (v : X ⟶ U), v ≫ μ = (σ s).app X)

include hone hmul ex hj split in
/-- Degree n of the comparison surjects up to one scalar after applying
any additive functor. The auxiliary complex need not be exact globally. -/
theorem clear_derived [HasProjectiveResolutions C] {D : Type*} [Category* D] [Abelian D]
    (T : C ⥤ D) [T.Additive] (n : ℕ) :
    let H := T.mapHomologicalComplex (ComplexShape.down ℕ) ⋙
      HomologicalComplex.homologyFunctor D _ n
    ∃ (s : S) (u : (T.leftDerived n).obj X ⟶ H.obj G),
      (T.leftDerived n).map ((σ s).app X) ≫ (Q.isoLeftDerivedObj T n).hom =
        u ≫ H.map j := by
  intro H
  obtain ⟨r,v,hv⟩ := split
  obtain ⟨s,g,hg,h⟩ := clear_segment σ P G ε hone hmul ex v (n+1)
  have hc (i) (hi : i ≤ n) : (g (i+1) ≫ j.f (i+1)) ≫ Q.complex.d (i+1) i =
      P.complex.d (i+1) i ≫ (g i ≫ j.f i) := by
    rw [Category.assoc, j.comm, ← Category.assoc, h i (Nat.lt_succ_of_le hi), Category.assoc]
  obtain ⟨f,hf⟩ := extend_comparison P Q n (fun i => g i ≫ j.f i) hc
  have comm : f.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ (σ (r*s)).app X := by
    rw [hf 0 (Nat.zero_le _), Category.assoc, hj, ← Category.assoc, hg, Category.assoc,
      Category.assoc, scalar_natural σ μ s, ← Category.assoc v, hv, hmul]
  obtain ⟨u,hu⟩ := factor_homology P Q T n j f g (fun i hi => h i (Nat.lt_succ_of_le hi)) hf
  refine ⟨r*s,(P.isoLeftDerivedObj T n).hom ≫ u,?_⟩
  rw [isoLeftDerivedObj_hom_naturality _ P Q f comm, hu, Category.assoc]

end CatLib.Frobenius.Hochschild
