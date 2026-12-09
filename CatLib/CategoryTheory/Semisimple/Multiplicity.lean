module

public import CatLib.CategoryTheory.Abelian.Finite
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Recovering a semisimple object from simple Hom dimensions

Each copy of a simple representative contributes its endomorphism dimension
to the dimension of maps from that representative (Schur's lemma).
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Classical

namespace CatLib

variable {C : Type*} [Category* C] [Abelian C]
attribute [local instance] Abelian.hasFiniteBiproducts Fintype.ofFinite

/-- The biproduct $\bigoplus_{S\in\mathrm{Irr}(C)} S^{\oplus\mu(S)}$ contains
`μ s` copies of the chosen representative `s.rep` of each simple class. -/
abbrev SimpleClass.biproduct [Finite (SimpleClass C)] (μ : SimpleClass C → ℕ) : C :=
  ⨁ fun i : (s : SimpleClass C) × Fin (μ s) => i.1.rep

/-- A finite semisimple object admits a decomposition using the fixed representatives. -/
theorem IsFiniteSemisimple.exists_rep_decomposition {X : C} (hX : IsFiniteSemisimple X) :
    ∃ (n : ℕ) (v : Fin n → SimpleClass C), Nonempty (X ≅ ⨁ fun j => (v j).rep) := by
  obtain ⟨n, V, hV, ⟨e⟩⟩ := hX
  let (j : Fin n) : Simple (V j) := hV j
  exact ⟨n, fun j => SimpleClass.of (V j),
    ⟨e ≪≫ biproduct.mapIso (fun j => (SimpleClass.repOfIso (V j)).symm)⟩⟩

variable (k : Type*) [Field k] [Linear k C]

/-- Projection onto the summands gives
$\mathrm{Hom}(Z,\bigoplus_i V_i) \cong \prod_i \mathrm{Hom}(Z,V_i)$
by sending `f` to the family `(πᵢ ∘ f)ᵢ`. -/
def homBiproductLinearEquiv {n : ℕ} (Z : C) (V : Fin n → C) :
    (Z ⟶ ⨁ V) ≃ₗ[k] ((i : Fin n) → Z ⟶ V i) where
  toFun f i := f ≫ biproduct.π V i
  invFun f := biproduct.lift f
  left_inv f := by ext i; simp
  right_inv f := by funext i; simp
  map_add' f g := by funext i; simp
  map_smul' r f := by funext i; simp

/-- If `e` decomposes `A` as a biproduct of `V`, additivity of `F` decomposes
its image. Taking Hom out of `Z` and counting dimensions therefore adds the summand dimensions. -/
theorem hom_finrank_map_of_decomposition [LocallyFinite k C] {A : C} {n : ℕ}
    {V : Fin n → C} (e : A ≅ ⨁ V) (F : C ⥤ C) [F.Additive] (Z : C) :
    Module.finrank k (Z ⟶ F.obj A) = ∑ i, Module.finrank k (Z ⟶ F.obj (V i)) := by
  let e' := F.mapIso e ≪≫ F.mapBiproduct V
  exact ((Linear.homCongr k (Iso.refl Z) e').trans
    (homBiproductLinearEquiv k Z (F.obj ∘ V))).finrank_eq.trans (Module.finrank_pi_fintype k)

variable [LocallyFinite k C]

/-- For a decomposition $X \cong \bigoplus_j S_{v(j)}$, Schur's lemma gives
$\dim_k\mathrm{Hom}(S_s,X) = |\{j \mid v(j)=s\}|\,\dim_k\mathrm{End}(S_s)$,
where $S_s$ is the chosen representative of class $s$. -/
theorem SimpleClass.finrank_hom_of_decomposition {X : C} {n : ℕ} (v : Fin n → SimpleClass C)
    (e : X ≅ ⨁ fun j => (v j).rep) (s : SimpleClass C) :
    Module.finrank k (s.rep ⟶ X) =
      Fintype.card {j // v j = s} * Module.finrank k (s.rep ⟶ s.rep) := by
  refine (hom_finrank_map_of_decomposition k e (𝟭 C) s.rep).trans ?_
  change ∑ j, Module.finrank k (s.rep ⟶ (v j).rep) = _
  have dim (j : Fin n) : Module.finrank k (s.rep ⟶ (v j).rep) =
      if v j = s then Module.finrank k (s.rep ⟶ s.rep) else 0 := by
    split_ifs with h
    · rw [h]
    · exact finrank_hom_simple_simple_eq_zero_of_not_iso k fun i =>
        h (by simpa using SimpleClass.of_eq_iff.mpr ⟨i.symm⟩)
  simp [dim, Fintype.card_subtype, ← Finset.sum_filter]

/-- A finite semisimple object decomposes as $X \cong \bigoplus_S S^{\oplus\mu(S)}$
whenever `dimₖ Hom(S,X) = μ(S) · dimₖ End(S)` for every simple representative `S`. -/
def IsFiniteSemisimple.isoSimpleBiproduct [Finite (SimpleClass C)] {X : C}
    (hX : IsFiniteSemisimple X) (μ : SimpleClass C → ℕ)
    (dim : ∀ s, Module.finrank k (s.rep ⟶ X) = μ s * Module.finrank k (s.rep ⟶ s.rep)) :
    X ≅ SimpleClass.biproduct μ := by
  apply Classical.choice
  obtain ⟨n, v, ⟨t⟩⟩ := hX.exists_rep_decomposition
  have count (s : SimpleClass C) : Fintype.card {j // v j = s} = μ s := by
    have : Nontrivial (s.rep ⟶ s.rep) := ⟨𝟙 _, 0, id_nonzero _⟩
    apply Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := k) (M := s.rep ⟶ s.rep))
    exact (s.finrank_hom_of_decomposition k v t).symm.trans (dim s)
  let reindex := (Equiv.sigmaFiberEquiv v).symm.trans
    (Equiv.sigmaCongrRight fun s => Fintype.equivFinOfCardEq (count s))
  exact ⟨t ≪≫ biproduct.whiskerEquiv (g := fun i : (s : SimpleClass C) × Fin (μ s) => i.1.rep)
    reindex (fun _ => Iso.refl _)⟩

/-- The dimension of the simple endomorphism algebra divides the dimension of
maps from that simple into any finite semisimple object. -/
theorem IsFiniteSemisimple.end_finrank_dvd {X : C} (hX : IsFiniteSemisimple X)
    (s : SimpleClass C) : Module.finrank k (s.rep ⟶ s.rep) ∣ Module.finrank k (s.rep ⟶ X) := by
  obtain ⟨n, v, ⟨t⟩⟩ := hX.exists_rep_decomposition
  rw [s.finrank_hom_of_decomposition k v t]
  exact dvd_mul_left _ _

end CatLib
