/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Centralizer.Properties
/-
The dagger of the matrix model `CatLib.FusionCategory.FusionMat.Basic` over the complex numbers: the conjugate
transpose, and its compatibility with the tensor product, the associativity morphisms, the unit
morphisms and the braiding when the F-symbols and the R-symbols are unitary. The Fibonacci
category over the complex numbers is a unitary modular category.
-/
public import CatLib.FusionCategory.Matrix.Braiding
public import CatLib.FusionCategory.Unitarity.Lifting.CStarOfPositive
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section
open CatLib
/-! # The dagger of the matrix model and the complex Fibonacci category -/

universe w v u uS

open CategoryTheory

namespace FusionMat

open scoped Classical ComplexOrder

attribute [local instance] Obj.fintype

variable {S : Type u}

/-- The conjugate transpose of a label-preserving matrix preserves labels. -/
theorem conjTranspose_mem {X Y : Obj ℂ S} {M : Matrix X.1 Y.1 ℂ} (hM : M ∈ homSubmodule X Y) :
    M.conjTranspose ∈ homSubmodule Y X := by
  intro j i h
  rw [Matrix.conjTranspose_apply, hM i j fun h' => h ⟨h'.1.symm, h'.1 ▸ h'.2⟩, star_zero]

/-- The adjoint of a morphism of the matrix model over `ℂ`: the conjugate transpose of its
matrix. -/
noncomputable def adjoint {X Y : Obj ℂ S} (f : X ⟶ Y) : Y ⟶ X :=
  ⟨f.1.conjTranspose, conjTranspose_mem f.2⟩

/-- The entries of the adjoint. -/
theorem adjoint_val {X Y : Obj ℂ S} (f : X ⟶ Y) (j : Y.1) (i : X.1) :
    (adjoint f).1 j i = starRingEnd ℂ (f.1 i j) := rfl

theorem adjoint_comp {X Y Z : Obj ℂ S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    adjoint (f ≫ g) = adjoint g ≫ adjoint f :=
  Subtype.ext (Matrix.conjTranspose_mul f.1 g.1)

theorem adjoint_adjoint {X Y : Obj ℂ S} (f : X ⟶ Y) : adjoint (adjoint f) = f :=
  Subtype.ext (Matrix.conjTranspose_conjTranspose f.1)

/-- The dagger of the matrix model over the complex numbers: the conjugate transpose. -/
noncomputable instance daggerCategory : CatLib.DaggerCategory (Obj ℂ S) :=
  DaggerCategory.ofInvolution (fun ⦃_ _⦄ => adjoint)
    (fun ⦃_ _ _⦄ => adjoint_comp) (fun ⦃_ _⦄ => adjoint_adjoint)

instance daggerLinear : DaggerLinear (Obj ℂ S) where
  add f g := Subtype.ext (Matrix.conjTranspose_add f.1 g.1)
  smul c f := Subtype.ext (Matrix.conjTranspose_smul c f.1)

/-- The dagger is positive: a morphism `f` with `f† ∘ f = 0`, in diagram order
`adjoint f ≫ f`, is zero. -/
theorem eq_zero_of_adjoint_comp_self {X Y : Obj ℂ S} (f : X ⟶ Y) (h : adjoint f ≫ f = 0) :
    f = 0 := by
  apply Subtype.ext
  have h' : f.1.conjTranspose * f.1 = 0 := congrArg Subtype.val h
  exact Matrix.conjTranspose_mul_self_eq_zero.1 h'

/-- The conjugate transpose of the matrix model is positive: a scalar of the form `f† ∘ f` is a
sum of squared absolute values of entries. -/
theorem isPositiveDagger : CatLib.TensorCategory.IsPositiveDagger (Obj ℂ S) := by
  intro X Y f c hf hc
  obtain ⟨i, j, hij⟩ : ∃ i j, f.1 i j ≠ 0 := by
    by_contra! h
    exact hf (hom_ext fun i j => (h i j).trans (zero_val i j).symm)
  have hi : X.2.2 i ≠ none := fun h0 => hij (val_eq_zero f fun hc' => hc'.2 h0)
  have e : ∑ j, f.1 i j * starRingEnd ℂ (f.1 i j) = c := by
    have h : (f ≫ adjoint f).1 i i = (c • 𝟙 X : X ⟶ X).1 i i :=
      congrArg (fun φ : X ⟶ X => φ.1 i i) hc
    rw [comp_val, smul_val, id_val, ite_eq_left ⟨rfl, hi⟩, mul_one] at h
    exact h
  refine ⟨∑ j, Complex.normSq (f.1 i j),
    Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨j, Finset.mem_univ _, Complex.normSq_pos.2 hij⟩, ?_⟩
  rw [← e, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun j _ => Complex.mul_conj _

variable [Fintype S] [DecidableEq S] (N : S → S → S → Prop) [∀ s t u, Decidable (N s t u)]

/-- The adjoint of a tensor product of morphisms is the tensor product of the adjoints. -/
theorem adjoint_tensorHom {X X' Y Y' : Obj ℂ S} (f : X ⟶ X') (g : Y ⟶ Y') :
    adjoint (tensorHom N f g) = tensorHom N (adjoint f) (adjoint g) := by
  apply hom_ext
  rintro ⟨i', j', u'⟩ ⟨i, j, u⟩
  rw [adjoint_val, tensorHom_val, tensorMat_apply, tensorHom_val, tensorMat_apply, adjoint_val,
    adjoint_val]
  by_cases hu : u = u'
  · subst hu
    by_cases hf : X.2.2 i = X'.2.2 i' ∧ X.2.2 i ≠ none
    · by_cases hg : Y.2.2 j = Y'.2.2 j' ∧ Y.2.2 j ≠ none
      · rw [← hf.1, ← hg.1]
        by_cases hl : tensorLabel N (X.2.2 i) (Y.2.2 j) u ≠ none
        · simp [hl]
        · simp [hl]
      · simp [val_eq_zero g hg]
    · simp [val_eq_zero f hf]
  · have hu' : ¬ u' = u := fun h => hu h.symm
    simp [hu, hu']

/-- With unitary F-symbols, the adjoint of an associativity morphism is its inverse. -/
theorem adjoint_assocHom {F G : S → S → S → S → S → S → ℂ}
    (hU : ∀ s t u v x y, G s t u v y x = starRingEnd ℂ (F s t u v x y)) (X Y Z : Obj ℂ S) :
    adjoint (assocHom N F X Y Z) = assocInv N G X Y Z := by
  apply hom_ext
  rintro ⟨i', ⟨j', l', y⟩, v'⟩ ⟨⟨i, j, x⟩, l, v⟩
  rw [adjoint_val, assocHom_val, assocMat_apply, assocInv_val, assocInvMat_apply]
  by_cases hc : i = i' ∧ j = j' ∧ l = l' ∧ v = v'
  · rw [ite_eq_left hc, ite_eq_left hc]
    rcases X.2.2 i with _ | s <;> rcases Y.2.2 j with _ | t <;> rcases Z.2.2 l with _ | w <;>
      simp only [adm, map_zero]
    by_cases hN : N s t x ∧ N x w v ∧ N t w y ∧ N s y v
    · rw [ite_eq_left hN, ite_eq_left hN, hU]
    · rw [ite_eq_right hN, ite_eq_right hN, map_zero]
  · rw [ite_eq_right hc, ite_eq_right hc, map_zero]

/-- The adjoint of the unit morphism `𝟙 ⊗ X ⟶ X` is its inverse. -/
theorem adjoint_lUnitorHom (e : S) (X : Obj ℂ S) :
    adjoint (lUnitorHom N e X) = lUnitorInv N e X := by
  apply hom_ext
  rintro i' ⟨a, i, u⟩
  rw [adjoint_val, lUnitorHom_val, lUnitorInv_val]
  split_ifs <;> simp

/-- The adjoint of the unit morphism `X ⊗ 𝟙 ⟶ X` is its inverse. -/
theorem adjoint_rUnitorHom (e : S) (X : Obj ℂ S) :
    adjoint (rUnitorHom N e X) = rUnitorInv N e X := by
  apply hom_ext
  rintro i' ⟨i, a, u⟩
  rw [adjoint_val, rUnitorHom_val, rUnitorInv_val]
  split_ifs <;> simp

/-- The matrix model over `ℂ` of coherent fusion data with unitary F-symbols, when it is a
fusion category, is a unitary fusion category for the conjugate transpose. -/
theorem isUnitaryFusion {F G : S → S → S → S → S → S → ℂ} {e : S} (h : Coherent N F G e)
    (hU : ∀ s t u v x y, G s t u v y x = starRingEnd ℂ (F s t u v x y))
    (hF : @CatLib.AdmitsFusion ℂ _ (Obj ℂ S) _ _ _ (monoidalCategory N F G e h)) :
    @CatLib.TensorCategory.IsUnitaryFusion (Obj ℂ S) _ _ _ (monoidalCategory N F G e h) hF _ _ :=
  letI := monoidalCategory N F G e h
  have : IsProperDagger (Obj ℂ S) := ⟨fun f hf => eq_zero_of_adjoint_comp_self f hf⟩
  have : UnitaryMonoidalCategory (Obj ℂ S) :=
    { tensor_dagger := fun f g => adjoint_tensorHom N f g
      associator_unitary := fun X Y Z => adjoint_assocHom N hU X Y Z
      leftUnitor_unitary := fun X => adjoint_lUnitorHom N e X
      rightUnitor_unitary := fun X => adjoint_rUnitorHom N e X }
  CatLib.TensorCategory.isUnitaryFusion_of_isPositiveDagger isPositiveDagger

end FusionMat

namespace FSymbol.Realization

open CategoryTheory MonoidalCategory Limits CatLib.TensorCategory

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {S : Type uS} [Fintype S] {N : S → S → S → Prop}
  (R : Realization k C N)

/-- If the braiding multiplies the basis vector of an admissible channel `u` of `s ⊗ t` by `c`
and that of `t ⊗ s` by `c'`, with `c c' ≠ 1`, then the objects of `s` and `t` do not centralize
each other. -/
theorem not_centralize {s t u : S} (h : N s t u) {c c' : k}
    (hc : R.v s t u ≫ (β_ (R.X s) (R.X t)).hom = c • R.v t s u)
    (hc' : R.v t s u ≫ (β_ (R.X t) (R.X s)).hom = c' • R.v s t u) (hne : c * c' ≠ 1) :
    ¬ Centralizes (R.X s) (R.X t) := by
  intro hcen
  simp only [Centralizes, doubleBraiding, Iso.trans_hom] at hcen
  have h1 : R.v s t u = (c * c') • R.v s t u := by
    conv_lhs => rw [← Category.comp_id (R.v s t u), ← hcen, reassoc_of% hc, Linear.smul_comp,
      hc', smul_smul]
  have h2 : (1 - c * c') • R.v s t u = 0 := by
    rw [sub_smul, one_smul, ← h1, sub_self]
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact hne (sub_eq_zero.1 h3).symm
  · have h4 := R.coeff_id u
    rw [← R.v_w s t u h, h3, zero_comp, R.coeff_zero] at h4
    exact zero_ne_one h4

/-- A braided category generated by a realisation of fusion rules containing the unit object
has trivial Müger centre as soon as every object of the realisation other than the unit object
fails to centralize some object. -/
theorem hasTrivialMugerCenter {e : S} (ε : 𝟙_ C ≅ R.X e) (hg : R.Generates)
    (hne : ∀ s, s ≠ e → ∃ Z : C, ¬ Centralizes (R.X s) Z) : HasTrivialMugerCenter C := by
  intro X hX
  obtain ⟨n, l, ι, π, h1, h2, h3⟩ := hg X
  have hl : ∀ a, l a = e := by
    intro a
    by_contra hla
    obtain ⟨Z, hZ⟩ := hne _ hla
    exact hZ (Centralizes.of_retract ⟨ι a, π a, h1 a⟩ (hX Z trivial))
  let b : Bicone (fun _ : Fin n => 𝟙_ C) :=
    { pt := X
      π := fun a => π a ≫ eqToHom (by rw [hl a]) ≫ ε.inv
      ι := fun a => ε.hom ≫ eqToHom (by rw [hl a]) ≫ ι a
      ι_π := fun a a' => by
        by_cases h : a = a'
        · subst h
          rw [dite_eq_left rfl, eqToHom_refl]
          simp only [Category.assoc]
          rw [reassoc_of% h1 a]
          simp
        · rw [dite_eq_right h]
          simp only [Category.assoc]
          rw [reassoc_of% h2 a a' h]
          simp }
  refine ⟨n, b, ⟨isBilimitOfTotal b ?_⟩, ⟨Iso.refl X⟩⟩
  rw [← h3]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [b]

end FSymbol.Realization

namespace FusionMat

open CategoryTheory

open scoped Classical

attribute [local instance] Obj.fintype

variable {S : Type u} [Fintype S] [DecidableEq S] {N : S → S → S → Prop}
  [∀ s t u, Decidable (N s t u)]

omit [Fintype S] [DecidableEq S] in
/-- Conjugating restricted R-symbols. -/
theorem conj_admR (hN : SymmFusion N) {R R' : S → S → S → ℂ}
    (hconj : ∀ s t u, R' t s u = starRingEnd ℂ (R s t u)) (a b : Option S) (u : S) :
    starRingEnd ℂ (admR N R a b u) = admR N R' b a u := by
  rcases a with _ | s <;> rcases b with _ | t <;> simp only [admR, map_zero]
  by_cases h : N s t u
  · rw [ite_eq_left h, ite_eq_left (hN s t u h), hconj]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (hN t s u h'), map_zero]

/-- In the matrix model over `ℂ`, the adjoint of the braiding with R-symbols `R` is the braiding
of the opposite pair with the conjugate R-symbols. -/
theorem adjoint_braidHom (hN : SymmFusion N) {R R' : S → S → S → ℂ}
    (hconj : ∀ s t u, R' t s u = starRingEnd ℂ (R s t u)) (X Y : Obj ℂ S) :
    adjoint (braidHom hN R X Y) = braidHom hN R' Y X := by
  apply hom_ext
  rintro ⟨j', i', u'⟩ ⟨i, j, u⟩
  rw [adjoint_val, braidHom_apply, braidHom_apply]
  by_cases hc : i = i' ∧ j = j' ∧ u = u'
  · obtain ⟨rfl, rfl, rfl⟩ := hc
    rw [ite_eq_left ⟨rfl, rfl, rfl⟩, ite_eq_left ⟨rfl, rfl, rfl⟩, conj_admR hN hconj]
  · rw [ite_eq_right hc, ite_eq_right fun h => hc ⟨h.2.1.symm, h.1.symm, h.2.2.symm⟩, map_zero]

end FusionMat
