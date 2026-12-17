/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:09:16 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.OperatorWords
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import CatLib.RingTheory.CountableSpecialization
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Characters of commuting operator systems

Evaluation on the tensor unit gives actual endomorphisms of the stages.
A countable spanning set for the scalar operators permits specialization
over an uncountable algebraically closed field. For two generating families,
finite-dimensional spaces of maps from the unit give such a spanning set.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory OperatorFamily
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
  {W : ℕ → C} (k : Type*) [Field k] [Linear k C]

/-- Evaluate a scalar family, using the canonical identification `Wₙ ⊗ 𝟙 ≅ Wₙ`. -/
def OperatorFamily.scalar (W : ℕ → C) :
    OperatorFamily W (𝟙_ C) →ₗ[k] ∀ n, End (W n) where
  toFun f n := (End.linearEquiv (R := k)).symm ((ρ_ (W n)).inv ≫ f n)
  map_add' f g := by funext n; simp [Preadditive.comp_add]
  map_smul' r f := by funext n; simp [Linear.comp_smul]

namespace OperatorFamily

theorem scalar_one : scalar k W (unit W) = 1 := by
  funext n
  apply End.ext
  exact (ρ_ (W n)).inv_hom_id

theorem scalar_mul (a b : OperatorFamily W (𝟙_ C)) :
    scalar k W ((a.product b).pre (λ_ (𝟙_ C)).inv) = scalar k W b * scalar k W a := by
  funext n
  apply End.ext
  have e := operatorValue_product (a n) (b n) (𝟙 _) (𝟙 _)
  simpa only [operatorValue, id_tensorHom, whiskerLeft_id, Category.comp_id,
    Category.id_comp] using! e

end OperatorFamily

variable [SymmetricCategory C] {k}
namespace OperatorSystem

theorem scalar_commute (S : OperatorSystem k W) {a b : OperatorFamily W (𝟙_ C)}
    (ha : a ∈ S.space _) (hb : b ∈ S.space _) : Commute (scalar k W a) (scalar k W b) := by
  rw [Commute, SemiconjBy, ← scalar_mul, ← scalar_mul, S.comm hb ha, pre_comp]
  simp [← unitors_equal]

variable [Uncountable k] [IsAlgClosed k]

/-- Specialize all scalar operators simultaneously, keeping `x` nonzero. -/
theorem exists_character (S : OperatorSystem k W)
    {L : Set (OperatorFamily W (𝟙_ C))} (hL : L.Countable)
    (span : Submodule.span k L = S.space (𝟙_ C)) {x : OperatorFamily W (𝟙_ C)}
    (hx : x ∈ S.space _) (hn : ¬ IsNilpotent (scalar k W x)) :
    ∃ χ : S.Character, χ.eval x ≠ 0 := by
  let s := scalar k W '' L
  let A := Algebra.adjoin k s
  have comm : s.Pairwise Commute := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ _
    exact S.scalar_commute (span ▸ Submodule.subset_span ha) (span ▸ Submodule.subset_span hb)
  have lift (v : OperatorFamily W (𝟙_ C)) (hv : v ∈ S.space _) : scalar k W v ∈ A := by
    have h : S.space (𝟙_ C) ≤ A.toSubmodule.comap (scalar k W) := by
      rw [← span, Submodule.span_le]
      exact fun a ha => Algebra.subset_adjoin ⟨a,ha,rfl⟩
    exact h hv
  let f : S.space (𝟙_ C) →ₗ[k] A :=
    ((scalar k W).comp (S.space _).subtype).codRestrict A.toSubmodule (fun v => lift v v.property)
  obtain ⟨φ,hφ⟩ := exists_character_adjoin (hL.image _) comm (f ⟨x,hx⟩) hn
  obtain ⟨l,hl⟩ := (φ.toLinearMap.comp f).exists_extend
  have e (a) (ha : a ∈ S.space (𝟙_ C)) : l a = φ (f ⟨a,ha⟩) :=
    LinearMap.congr_fun hl ⟨a,ha⟩
  refine ⟨⟨l, ?_, ?_⟩, ?_⟩
  · rw [e _ S.one, show f ⟨_, S.one⟩ = 1 from Subtype.ext (scalar_one k), map_one]
  · intro a b ha hb
    rw [e _ (S.pre (S.product ha hb) _), e _ ha, e _ hb, mul_comm (φ _) (φ _), ← map_mul]
    exact congrArg φ (Subtype.ext (scalar_mul k a b))
  · exact (e _ hx).symm ▸ hφ

end OperatorSystem

namespace OperatorFamily
variable [MonoidalPreadditive C] [MonoidalLinear k C] {X Y : C}
  {a : OperatorFamily W X} {b : OperatorFamily W Y}

/-- Each word contributes only finitely many independent scalar operators,
even though the stages have no uniform dimension bound. -/
theorem CommutingPair.countable_span (p : CommutingPair a b)
    [∀ Z : C, Module.Finite k (𝟙_ C ⟶ Z)] :
    ∃ L : Set (OperatorFamily W (𝟙_ C)), L.Countable ∧
      Submodule.span k L = (p.system k).space (𝟙_ C) := by
  let B (w : Word) := Module.finBasis k (𝟙_ C ⟶ w.obj X Y)
  let I := Σ w : Word, Fin (Module.finrank k (𝟙_ C ⟶ w.obj X Y))
  let v (i : I) := (word a b i.1).pre (B i.1 i.2)
  refine ⟨Set.range v, Set.countable_range _, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact word_mem a b k _ _
  · change wordSpace a b k _ ≤ _
    apply Submodule.span_le.mpr
    rintro _ ⟨w,f,rfl⟩
    have h : f ∈ Submodule.span k (Set.range (B w)) := by rw [(B w).span_eq]; trivial
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact Submodule.subset_span (Set.mem_range_self (f := v) ⟨w,i⟩)
    | zero => rw [pre_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ih jh => rw [pre_add]; exact Submodule.add_mem _ ih jh
    | smul r _ _ ih => rw [pre_smul]; exact Submodule.smul_mem _ r ih

end OperatorFamily
end CatLib
