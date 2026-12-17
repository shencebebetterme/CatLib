/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:54:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DescendMatrices

/-! # A finite field of definition for the lattice bases

Adjoin the entries of the basis changes and their inverses. The two
inverse identities descend by injectivity. Restricting the valuation
ring to this field preserves the integral coordinates.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Reynolds
open IntermediateField PlacePermutation ValuedDescent
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

universe u v s
variable {K : Type u} [Field K] {L : Type*} [Field L]
    {I : Type v} {S : Type s} {d : I → ℕ} {p q : S → I → ℕ}

private theorem restrict_unit [Algebra K L] {A : IntermediateField K L} {n : ℕ}
    (g : Reynolds.GL n L) (h : ∀ i j, g.val i j ∈ A) (h' : ∀ i j, g.inv i j ∈ A) :
    ∃ a : Reynolds.GL n A, a.val.map A.val = g.val := by
  let a : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => ⟨_, h i j⟩
  let b : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => ⟨_, h' i j⟩
  have ha : a.map A.val = g.val := rfl
  have hb : b.map A.val = g.inv := rfl
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · apply Matrix.map_injective (f := A.val) A.val.injective
    dsimp only
    rw [Matrix.map_mul (f := A.val), ha, hb, g.val_inv, Matrix.map_one _ (map_zero A.val) (map_one A.val)]
  · apply Matrix.map_injective (f := A.val) A.val.injective
    dsimp only
    rw [Matrix.map_mul (f := A.val), ha, hb, g.inv_val, Matrix.map_one _ (map_zero A.val) (map_one A.val)]

variable [Fintype I]

theorem finite_group_field [Algebra K L] [Algebra.IsAlgebraic K L] (g : GroupTuple d L) :
    ∃ A : IntermediateField K L, FiniteDimensional K A ∧
      ∃ a : GroupTuple d A, mapGroup A.val.toRingHom a = g := by
  let J := Σ i, Fin (d i) × Fin (d i)
  let f (z : J) := (g z.1).val z.2.1 z.2.2
  let b (z : J) := (g z.1).inv z.2.1 z.2.2
  let T := Set.range f ∪ Set.range b
  have ht : T.Finite := (Set.finite_range f).union (Set.finite_range b)
  let : Finite T := ht.to_subtype
  let A := adjoin K T
  have h (i : I) (j k : Fin (d i)) : (g i).val j k ∈ A :=
    subset_adjoin K T (Or.inl ⟨⟨i,j,k⟩, rfl⟩)
  have h' (i : I) (j k : Fin (d i)) : (g i).inv j k ∈ A :=
    subset_adjoin K T (Or.inr ⟨⟨i,j,k⟩, rfl⟩)
  choose a ha using fun i => restrict_unit (g i) (h i) (h' i)
  exact ⟨A, finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral,
    a, funext fun i => Units.ext (ha i)⟩

variable {w : AbsoluteValue K ℝ≥0} [CharZero K] [Fintype S]

/-- Lemma 5.3 for mixed tensors over fields of characteristic zero and
positive residue characteristic. The valuation extends the given unit ball. -/
theorem integral_basis_finite (hw : IsNonarchimedean w) {l : ℕ} (hl : l.Prime)
    (hwl : w l < 1) {x : Entry d p q → K} (hx : Contractions w x) :
    ∃ (F : Type (max u v)) (_ : Field F) (_ : Algebra K F) (_ : FiniteDimensional K F)
      (V : ValuationSubring F) (a : GroupTuple d F),
      (∀ c, algebraMap K F c ∈ V ↔ w c ≤ 1) ∧
        ∀ z, act p q a (algebraMap K F ∘ x) z ∈ V := by
  obtain ⟨L, _, e, W, g, hw', hg⟩ := integral_basis_extension hw hl hwl hx
  let : Algebra K L := e.toAlgebra
  let B := AlgebraicClosure L
  let f := algebraMap L B
  obtain ⟨R, hr⟩ := extend_valuation f W
  let A := algebraicClosure K B
  let : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  let V := R.comap A.val.toRingHom
  have hv (c : K) : algebraMap K A c ∈ V ↔ w c ≤ 1 := (hr (e c)).trans (hw' c)
  have hn : algebraMap K A (l : K)⁻¹ ∉ V := by
    rw [hv, map_inv₀, not_le, one_lt_inv₀ (w.pos (Nat.cast_ne_zero.mpr hl.ne_zero))]
    exact hwl
  have he := realize A.val.toRingHom V R (fun _ => Iff.rfl) hn
  have hm (z) : act p q (mapGroup f g) (A.val.toRingHom ∘ (algebraMap K A ∘ x)) z ∈ R := by
    change act p q (mapGroup f g) (f ∘ (e ∘ x)) z ∈ R
    rw [← map_act]
    exact (hr _).mpr (hg z)
  obtain ⟨a, ha⟩ := descend_basis he _ hm
  obtain ⟨F, hF, b, hb⟩ := finite_group_field (K := K) a
  refine ⟨F, inferInstance, inferInstance, hF, V.comap F.val.toRingHom, b, hv, fun z => ?_⟩
  rw [ValuationSubring.mem_comap]
  change (F.val.toRingHom ∘ act p q b (algebraMap K F ∘ x)) z ∈ V
  rw [map_act, hb]
  exact ha z

/-- One can use any prescribed algebraically closed valued extension.
This keeps the field fixed as the finite collection varies. -/
theorem integral_basis_in [Algebra K L] [IsAlgClosed L]
    (hw : IsNonarchimedean w) {l : ℕ} (hl : l.Prime) (hwl : w l < 1)
    {x : Entry d p q → K} (hx : Contractions w x)
    (W : ValuationSubring L) (hW : ∀ c, algebraMap K L c ∈ W ↔ w c ≤ 1) :
    ∃ a : GroupTuple d L, ∀ z, act p q a (algebraMap K L ∘ x) z ∈ W := by
  obtain ⟨F, _, _, _, V, g, hv, hg⟩ := integral_basis_finite hw hl hwl hx
  let : Fintype (F →ₐ[K] L) := Fintype.ofFinite _
  obtain ⟨σ, hσ⟩ := valued_conjugate (E := K) V W (fun c => (hv c).trans (hW c).symm)
  refine ⟨mapGroup σ.toRingHom g, fun z => ?_⟩
  have he : algebraMap K L ∘ x = σ.toRingHom ∘ (algebraMap K F ∘ x) :=
    funext fun i => (σ.commutes (x i)).symm
  rw [he, ← map_act]
  exact (hσ _).mpr (hg z)

/-- A finite stage of §5.5 over the original algebraically closed field. -/
theorem integral_basis [IsAlgClosed K] (hw : IsNonarchimedean w) {l : ℕ} (hl : l.Prime)
    (hwl : w l < 1) {x : Entry d p q → K} (hx : Contractions w x) :
    ∃ a : GroupTuple d K, ∀ z, w (act p q a x z) ≤ 1 := by
  let v : Valuation K ℝ≥0 := ⟨w.toMonoidWithZeroHom, hw⟩
  exact integral_basis_in hw hl hwl hx v.valuationSubring (fun _ => Iff.rfl)

end CatLib.Frobenius.Reynolds
