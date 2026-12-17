/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:49:06 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.SimpleQuotients

/-! # Finite sums of simples in an abelian category

A quotient of a finite sum of simples admits a section. We use a composition
series of the target, so the argument works in any length category.
-/

@[expose] public section
namespace CatLib.IsFiniteSemisimple

open CategoryTheory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [Abelian C] {X Y : C}

/-- A decomposition of `Y` into simples can be transported along `X ≅ Y`. -/
theorem of_iso (h : IsFiniteSemisimple Y) (e : X ≅ Y) : IsFiniteSemisimple X := by
  obtain ⟨n, V, hV, ⟨t⟩⟩ := h
  exact ⟨n, V, hV, ⟨e ≪≫ t⟩⟩

/-- A simple object is a sum of one simple. -/
theorem of_simple (X : C) [Simple X] : IsFiniteSemisimple X :=
  ⟨1, fun _ => X, fun _ => inferInstance, ⟨(biproductUniqueIso (fun _ : Fin 1 => X)).symm⟩⟩

/-- Reindex a finite family of simples by `Fin (Fintype.card ι)`. -/
theorem of_simples {ι : Type} [Finite ι] (V : ι → C) (hV : ∀ i, Simple (V i)) :
    IsFiniteSemisimple (⨁ V) := by
  let := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  exact ⟨_, V ∘ e.symm, fun i => hV _, ⟨biproduct.whiskerEquiv e (fun i => eqToIso (by simp))⟩⟩

/-- Flatten a finite sum of finite sums of simples by indexing the summands by pairs. -/
theorem biproduct {ι : Type} [Finite ι] (V : ι → C) (h : ∀ i, IsFiniteSemisimple (V i)) :
    IsFiniteSemisimple (⨁ V) := by
  choose n W hW e using h
  exact (of_simples (fun p : Σ i, Fin (n i) => W p.1 p.2) (fun p => hW p.1 p.2)).of_iso
    (biproduct.mapIso (fun i => (e i).some) ≪≫ biproductBiproductIso (fun i => Fin (n i)) W)

/-- Binary sums preserve finite semisimplicity. -/
theorem biprod (hX : IsFiniteSemisimple X) (hY : IsFiniteSemisimple Y) :
    IsFiniteSemisimple (X ⊞ Y) := by
  have h : ∀ i, IsFiniteSemisimple (pairFunction X Y i) := by
    intro i
    cases i
    · exact hX
    · exact hY
  exact (biproduct _ h).of_iso (biprod.uniqueUpToIso X Y
    ((Bicone.toBinaryBiconeIsBilimit _).symm (biproduct.isBilimit (pairFunction X Y)))).symm

/-- An epimorphism `p : P ⟶ X` from a finite sum of simples onto a finite-length
object splits, and `X` is a finite sum of simples. Split off the last simple
quotient of the filtration and correct the section on its complement. -/
theorem quotient {P : C} (hP : IsFiniteSemisimple P) (p : P ⟶ X) [Epi p]
    (finite : HasFiniteLength X) : IsFiniteSemisimple X ∧ IsSplitEpi p := by
  obtain ⟨series⟩ := finite
  induction series with
  | zero h =>
    let V : Fin 0 → C := Fin.elim0
    have z : IsZero (⨁ V) := by
      rw [IsZero.iff_id_eq_zero]
      exact biproduct.hom_ext _ _ fun j => j.elim0
    exact ⟨(of_simples V fun i => i.elim0).of_iso (h.iso z),
      IsSplitEpi.mk' ⟨0, h.eq_of_src _ _⟩⟩
  | snoc S hs simple _ ih =>
    let := hs.epi_g
    let := hP.isSplitEpi (p ≫ S.g)
    let t := section_ (p ≫ S.g)
    let s := ShortComplex.Splitting.ofExactOfSection S hs.exact (t ≫ p)
      (by rw [Category.assoc, IsSplitEpi.id]) hs.mono_f
    let := epi_of_epi_fac s.f_r
    obtain ⟨h₁, split⟩ := ih (p ≫ s.r)
    refine ⟨(h₁.biprod (of_simple S.X₃)).of_iso s.isoBinaryBiproduct, ?_⟩
    let u := section_ (p ≫ s.r)
    have correction : u ≫ p - (u ≫ p ≫ S.g) ≫ s.s = S.f := by
      calc
        _ = (u ≫ p) ≫ (𝟙 _ - S.g ≫ s.s) := by simp [Preadditive.comp_sub]
        _ = S.f := by
          rw [← s.r_f, Category.assoc, ← Category.assoc p, ← Category.assoc u,
            IsSplitEpi.id, Category.id_comp]
    refine IsSplitEpi.mk' ⟨s.r ≫ (u - (u ≫ p ≫ S.g) ≫ t) + S.g ≫ t, ?_⟩
    rw [Preadditive.add_comp, Category.assoc s.r, Preadditive.sub_comp,
      Category.assoc _ t p, Category.assoc S.g t p]
    change s.r ≫ (u ≫ p - (u ≫ p ≫ S.g) ≫ s.s) + S.g ≫ s.s = _
    rw [correction, s.id]

/-- A subquotient of a finite sum of simples in a length category remains semisimple. -/
theorem subquotient (finite : ∀ A : C, HasFiniteLength A) (hY : IsFiniteSemisimple Y)
    (h : IsSubquotientOf X Y) : IsFiniteSemisimple X := by
  obtain ⟨U, i, p, mi, ep⟩ := h
  obtain ⟨⟨⟨t, ht⟩⟩⟩ := (hY.quotient (cokernel.π i) (finite _)).2
  let s := ShortComplex.Splitting.ofExactOfSection (ShortComplex.cokernelSequence i)
    (ShortComplex.cokernelSequence_exact i) t ht mi
  let r : Y ⟶ U := s.r
  let : Epi r := epi_of_epi_fac (show i ≫ r = 𝟙 U from s.f_r)
  exact ((hY.quotient r (finite U)).1.quotient p (finite _)).1

end CatLib.IsFiniteSemisimple
