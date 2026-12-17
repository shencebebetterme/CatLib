/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:33:52 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SocleExistence
public import CatLib.CategoryTheory.Abelian.SocleStep
import CatLib.CategoryTheory.Abelian.FiniteProjectiveGenerator

/-! # Loewy length from the socle filtration (EGNO §1.13)

A maximal stage of the filtration exists by the ascending chain condition.
Its quotient has zero socle and hence vanishes, so the filtration reaches
the whole object. The first such stage defines the Loewy length.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Limits
open scoped Classical

variable {C : Type*} [Category* C] [Abelian C] {X : C}

/-- A finite-length object with zero socle is zero: a nonzero object
would have a simple subobject. -/
theorem IsSocle.isZero_iff {S : Subobject X} (h : IsSocle S) (finite : HasFiniteLength X) :
    IsZero (S : C) ↔ IsZero X := by
  refine ⟨fun z => ?_, fun hx => IsZero.of_mono S.arrow hx⟩
  by_contra nz
  obtain ⟨A, simple, i, mi⟩ := finite.exists_simple_mono nz
  obtain ⟨f, hf⟩ := h.factors (IsFiniteSemisimple.of_simple _) i
  exact Simple.not_isZero A (IsZero.of_mono_eq_zero i (by rw [← hf, z.eq_zero_of_tgt f, zero_comp]))

/-- Once a step of the socle filtration stops growing it has reached the
whole object. It suffices that the quotient by this stage have finite length. -/
theorem IsSocle.eq_top_of_pullback_le (S : Subobject X)
    {W : Subobject (cokernel S.arrow)} (hW : IsSocle W)
    (finite : HasFiniteLength (cokernel S.arrow))
    (hle : (Subobject.pullback (cokernel.π S.arrow)).obj W ≤ S) : S = ⊤ := by
  let P := (Subobject.pullback (cokernel.π S.arrow)).obj W
  obtain ⟨i, p, z, hi, hp, ex⟩ := shortExact_pullback_cokernel S W
  have ep : Epi p := ex.epi_g
  have zero : W.arrow = 0 := by
    apply (cancel_epi p).mp
    rw [hp, ← Subobject.ofLE_arrow (X := P) hle, Category.assoc, cokernel.condition,
      comp_zero, comp_zero]
  have hz := (hW.isZero_iff finite).mp (IsZero.of_mono_eq_zero W.arrow zero)
  have := Preadditive.epi_of_isZero_cokernel S.arrow hz
  exact (Subobject.isIso_arrow_iff_eq_top S).mp (isIso_of_mono_of_epi _)

/-- The socle filtration of every object in an abelian length category terminates. -/
theorem exists_socleLayer_top_of_finiteLength (finite : ∀ X : C, HasFiniteLength X)
    (X : C) : ∃ n, IsSocleLayer X n ⊤ := by
  have := (finite X).isNoetherianObject
  let stage (S : Subobject X) := ∃ n, IsSocleLayer X n S
  obtain ⟨S, ⟨n, hS⟩, maximal⟩ := exists_maximal_of_wellFoundedGT stage ⟨⊥, 0, .zero⟩
  obtain ⟨W, hW, _⟩ := (finite (cokernel S.arrow)).exists_semisimple_socle
  obtain ⟨i, _, _, hi, _, _⟩ := shortExact_pullback_cokernel S W
  have le := Subobject.le_of_comm i hi
  have top := hW.eq_top_of_pullback_le S (finite _) (maximal ⟨_, hS.succ W hW⟩ le)
  exact ⟨n, top ▸ hS⟩

variable (k : Type*) [Field k] [Linear k C] [LocallyFinite k C]
include k

/-- Every object in a locally finite abelian category has finite Loewy length. -/
theorem exists_socleLayer_top (X : C) : ∃ n, IsSocleLayer X n ⊤ :=
  exists_socleLayer_top_of_finiteLength (LocallyFinite.finite_length k) X

/-- The first stage at which the socle filtration reaches all of `X`. -/
def loewyLength (X : C) : ℕ := Nat.find (exists_socleLayer_top k X)

theorem loewyLength_spec (X : C) : IsSocleLayer X (loewyLength k X) ⊤ :=
  Nat.find_spec (exists_socleLayer_top k X)

theorem loewyLength_le {n : ℕ} (h : IsSocleLayer X n ⊤) : loewyLength k X ≤ n :=
  Nat.find_min' (exists_socleLayer_top k X) h

/-- The indexing shift in EGNO 1.13.2: the zeroth coradical stage consists
of objects of Loewy length at most one. -/
theorem mem_coradicalFiltration_iff_loewyLength_le (X : C) (i : ℕ) :
    coradicalFiltration C i X ↔ loewyLength k X ≤ i + 1 := by
  constructor
  · rintro ⟨n, hn, layer⟩
    exact (loewyLength_le k layer).trans hn
  · exact fun h => ⟨_, h, loewyLength_spec k X⟩

end CatLib
