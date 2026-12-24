/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:45:06 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.RelativeLift
public import CatLib.CategoryTheory.Homological.Bar.Injective

/-! # Syzygies and allowable short exact sequences

Use the cokernel of the incoming differential. A map out of the
syzygy is then exactly a cocycle. The zeroth syzygy is the object
being resolved.
-/

@[expose] public section
noncomputable section
namespace CatLib.Augmented
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [Abelian C] (P : Augmented C)

abbrev part (n : ℕ) := ShortComplex.mk _ _ (P.square n)

/-- The syzygy after `n` projective terms. -/
def syzygy : ℕ → C
  | 0 => P.obj 0
  | n+1 => (P.part (n+1)).opcycles

def project : (n : ℕ) → (P.obj (n+1) ⟶ P.syzygy n)
  | 0 => P.d 0
  | n+1 => (P.part (n+1)).pOpcycles

def embed : (n : ℕ) → (P.syzygy n ⟶ P.obj n)
  | 0 => 𝟙 _
  | n+1 => (P.part (n+1)).fromOpcycles

@[reassoc (attr := simp)]
theorem project_embed (n : ℕ) : P.project n ≫ P.embed n = P.d n := by
  cases n with
  | zero => exact comp_id _
  | succ n => exact (P.part (n+1)).p_fromOpcycles

@[reassoc (attr := simp)]
theorem d_project (n : ℕ) : P.d (n+1) ≫ P.project n = 0 := by
  cases n with
  | zero => exact P.square 0
  | succ n => exact (P.part (n+1)).f_pOpcycles

instance project_epi (n : ℕ) : Epi (P.project (n+1)) :=
  inferInstanceAs (Epi (P.part (n+1)).pOpcycles)

@[reassoc (attr := simp)]
theorem embed_project (n : ℕ) : P.embed (n+1) ≫ P.project n = 0 := by
  rw [← cancel_epi (P.project (n+1)), project_embed_assoc, d_project, comp_zero]

/-- A single stage of a resolution. -/
def stage (n : ℕ) : ShortComplex C :=
  ShortComplex.mk _ _ (P.embed_project n)

variable {P} {D : Type*} [Category* D] {U : C ⥤ D} (hP : P.Resolves U)
include hP

namespace Resolves

theorem epi_project (n : ℕ) : Epi (P.project n) := by
  cases n with
  | zero => exact hP.epi
  | succ n => infer_instance

theorem mono_embed (n : ℕ) : Mono (P.embed n) := by
  cases n with
  | zero => exact inferInstanceAs (Mono (𝟙 (P.obj 0)))
  | succ n => exact (hP.exact (n+1)).mono_fromOpcycles

theorem tail_exact (m : ℕ) :
    (ShortComplex.mk _ _ (P.d_project m)).Exact := by
  let c : ShortComplex.mk _ _ (P.d_project m) ⟶ P.part m :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := P.embed m
      comm₁₂ := by simp [part]
      comm₂₃ := by simp [part] }
  let := hP.mono_embed m
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono c).mpr (hP.exact m)

theorem shortExact (n : ℕ) : (P.stage n).ShortExact := by
  let S := ShortComplex.mk _ _ (P.d_project n)
  let b : S ⟶ P.stage n :=
    { τ₁ := P.project (n+1)
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by simp [S, stage]
      comm₂₃ := by simp [S, stage] }
  exact { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono b).mp (hP.tail_exact n)
          mono_f := hP.mono_embed (n+1)
          epi_g := hP.epi_project n }

end Resolves

namespace Resolves

variable [U.PreservesEpimorphisms] [U.PreservesMonomorphisms]

theorem split_project (n : ℕ) : IsSplitEpi (U.map (P.project n)) := by
  obtain ⟨s, hs⟩ := hP.allowable n
  let := hP.epi_project n
  let := hP.mono_embed n
  refine IsSplitEpi.mk' ⟨U.map (P.embed n) ≫ s, ?_⟩
  apply (cancel_epi (U.map (P.project n))).mp
  apply (cancel_mono (U.map (P.embed n))).mp
  rw [comp_id, assoc, assoc, assoc, ← U.map_comp, project_embed,
    ← assoc (U.map (P.project n)), ← U.map_comp, project_embed, hs]

theorem split_embed (n : ℕ) : IsSplitMono (U.map (P.embed (n+1))) :=
  split_fromOpcycles (P.part (n+1)) (hP.exact (n+1)) (hP.allowable (n+1))

end Resolves

end CatLib.Augmented
