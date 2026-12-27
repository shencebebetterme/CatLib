/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Endomorphism rings and semisimplicity: quasi-inverses, splittings and chain conditions.
-/
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Schur
public import Mathlib.CategoryTheory.Subobject.ArtinianObject
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section
/-! # Endomorphism rings and semisimplicity -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits

universe v u

section Ring

variable {R : Type u} [Ring R]

/-- In a semisimple ring every element `a` has a quasi-inverse `b`, with `a * b * a = a`:
right multiplication by `a` maps `R` onto a direct summand of `R`, along a direct summand. -/
theorem exists_mul_mul_eq_of_isSemisimpleRing [IsSemisimpleRing R] (a : R) :
    ∃ b : R, a * b * a = a := by
  let ρ : R →ₗ[R] R := LinearMap.toSpanSingleton R R a
  obtain ⟨s, hs⟩ := IsSemisimpleModule.lifting_property ρ.rangeRestrict
    ρ.surjective_rangeRestrict LinearMap.id
  obtain ⟨t, ht⟩ := IsSemisimpleModule.extension_property (LinearMap.range ρ).subtype
    (Submodule.injective_subtype _) LinearMap.id
  have ha : a = (LinearMap.range ρ).subtype ⟨a, 1, by simp [ρ]⟩ := rfl
  have h1 : t a = ⟨a, 1, by simp [ρ]⟩ := by
    conv_lhs => rw [ha]
    exact LinearMap.congr_fun ht _
  have h2 : s (t a) = a * s (t 1) := by
    have : a = a • (1 : R) := by simp
    conv_lhs => rw [this, map_smul, map_smul, smul_eq_mul]
  have h3 : ρ (s (t a)) = a := by
    have := congrArg Subtype.val (LinearMap.congr_fun hs (t a))
    simpa [h1] using this
  refine ⟨s (t 1), ?_⟩
  rw [← h2]
  simpa [ρ] using h3

end Ring

section Category

variable {C : Type u} [Category.{v} C]

/-- A finite biproduct has semisimple endomorphism ring if its summands are nonzero
and every nonzero morphism between them is invertible. This criterion needs no kernels. -/
theorem isSemisimpleRing_end_of_bicone_of_isIso [Preadditive C] {n : ℕ} {S : Fin n → C}
    (b : Bicone S) (hb : b.IsBilimit) (hId : ∀ i, 𝟙 (S i) ≠ 0)
    (hIso : ∀ i j (f : S i ⟶ S j), f ≠ 0 → IsIso f) :
    IsSemisimpleRing (End b.pt) := by
  let e : Fin n → End b.pt := fun i => End.of (b.π i ≫ b.ι i)
  have htot : ∑ i, e i = 1 := by
    apply End.ext
    rw [End.sum_asHom]
    exact IsBilimit.total hb
  refine isSemisimpleModule_of_isSemisimpleModule_submodule'
    (p := fun i => Submodule.span (End b.pt) {e i}) (fun i => ?_) ?_
  · have : IsSimpleModule (End b.pt) (Submodule.span (End b.pt) {e i}) := by
      rw [isSimpleModule_iff_toSpanSingleton_surjective]
      have hιπ : b.ι i ≫ b.π i = 𝟙 (S i) := bicone_ι_π_self b i
      refine ⟨?_, ?_⟩
      · refine ⟨⟨⟨e i, Submodule.subset_span rfl⟩, 0, fun h => ?_⟩⟩
        have h0 : e i = 0 := congrArg Subtype.val h
        have h1 : b.ι i ≫ (e i).asHom ≫ b.π i = 𝟙 (S i) := by
          change b.ι i ≫ (b.π i ≫ b.ι i) ≫ b.π i = 𝟙 (S i)
          rw [Category.assoc, hιπ, Category.comp_id, hιπ]
        rw [h0, End.zero_asHom, zero_comp, comp_zero] at h1
        exact hId i h1.symm
      · rintro ⟨x, hx⟩ hx0 ⟨y, hy⟩
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
        obtain ⟨r', rfl⟩ := Submodule.mem_span_singleton.1 hy
        -- `r • e i = e i ≫ r`; the morphism `u : S i ⟶ b.pt` is not zero
        let u : S i ⟶ b.pt := b.ι i ≫ r.asHom
        have hu : u ≠ 0 := by
          intro h
          apply hx0
          apply Subtype.ext
          apply End.ext
          change (b.π i ≫ b.ι i) ≫ r.asHom = 0
          rw [Category.assoc, show b.ι i ≫ r.asHom = 0 from h, comp_zero]
        have hex : ∃ j, u ≫ b.π j ≠ 0 := by
          by_contra hcon
          simp only [not_exists, not_not] at hcon
          apply hu
          calc u = u ≫ ∑ j, b.π j ≫ b.ι j := by rw [IsBilimit.total hb, Category.comp_id]
            _ = 0 := by
              rw [Preadditive.comp_sum]
              exact Finset.sum_eq_zero fun j _ => by rw [reassoc_of% (hcon j), zero_comp]
        obtain ⟨j, hj⟩ := hex
        have : IsIso (u ≫ b.π j) := hIso i j _ hj
        let t : End b.pt := End.of (b.π j ≫ inv (u ≫ b.π j) ≫ b.ι i)
        refine ⟨r' * t, ?_⟩
        apply Subtype.ext
        apply End.ext
        change ((b.π i ≫ b.ι i) ≫ r.asHom) ≫ (b.π j ≫ inv (u ≫ b.π j) ≫ b.ι i) ≫ r'.asHom =
          (b.π i ≫ b.ι i) ≫ r'.asHom
        have h2 : b.ι i ≫ r.asHom ≫ b.π j ≫ inv (u ≫ b.π j) = 𝟙 (S i) := by
          have h3 : (u ≫ b.π j) ≫ inv (u ≫ b.π j) = 𝟙 (S i) := IsIso.hom_inv_id _
          rw [← h3]
          simp only [u, Category.assoc]
        simp only [Category.assoc]
        rw [reassoc_of% h2]
    infer_instance
  · rw [eq_top_iff]
    intro x _
    have hx : x = ∑ i, x * e i := by rw [← Finset.mul_sum, htot, mul_one]
    rw [hx]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.mem_iSup_of_mem i
      (Submodule.mem_span_singleton.2 ⟨x, rfl⟩)

/-- The endomorphism ring of a finite direct sum of simple objects is a semisimple ring: it
is the sum of the left ideals generated by the projections onto the summands, and each of
them is a simple module, because a non-zero morphism from a simple summand `S i` to the sum
is, by Schur's lemma, split by the projection onto some summand. -/
theorem isSemisimpleRing_end_of_bicone [Preadditive C] [HasKernels C] {n : ℕ} {S : Fin n → C}
    (b : Bicone S) (hb : b.IsBilimit) (hS : ∀ i, Simple (S i)) :
    IsSemisimpleRing (End b.pt) := by
  apply isSemisimpleRing_end_of_bicone_of_isIso b hb
  · intro i
    let := hS i
    exact id_nonzero _
  · intro i j f hf
    let := hS i
    let := hS j
    exact isIso_of_hom_simple hf

end Category

end CatLib.TensorCategory
