/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:39:10 +08:00
-/
module

public import CatLib.Models.WZW.OddOrthogonal.Signature
public import CatLib.Modular.WZW.OddOrthogonal.Separation
public import CatLib.FusionCategory.Signature.Separation

/-! # An infinite family distinguished modulo pointed Witt classes -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType Signature
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- Odd orthogonal categories at level equal to the dimension of the vector representation. -/
def diagonalClass (i : ℕ) : WittGroup ℂ :=
  quantumClass (.B (rankAt i) (rank_ge i)) (2 * rankAt i + 1)

theorem detect (i : ℕ) (s : Finset ℕ) : ∃ σ : ℂ ≃+* ℂ,
    fp (σ.trans σ) (diagonalClass i) ≠ 0 ∧
    ∀ j ∈ s, j ≠ i → fp (σ.trans σ) (diagonalClass j) = 0 := by
  obtain ⟨σ,hi,hj⟩ := isolate i s
  obtain ⟨y,hy,e⟩ := vacuum_moved (rank_ge i) σ (t := previous i) rfl hi
  refine ⟨σ,?_,?_⟩
  · rw [diagonalClass,quantum_sign _ _ _ hy.ne e,ite_eq_right hy.not_gt]
    exact (by decide : Additive.ofMul (-1 : ℤˣ) ≠ 0)
  · intro j h ne
    have p := vacuumEntry_pos (B (rankAt j) (rank_ge j)) (2*rankAt j+1)
      (Weight.vacuum _ _)
    rw [diagonalClass,quantum_sign _ _ _ p.ne' (vacuum_fixed (rank_ge j) σ (hj j h ne)),
      ite_eq_left p]

theorem separated : Separated (Witt.pointedSubgroup ℂ) diagonalClass := by
  intro i s
  obtain ⟨σ,h⟩ := detect i s
  exact ⟨fp (σ.trans σ),pointed_ker σ,h⟩

def pointedImage : AddSubgroup (SuperWittGroup ℂ) :=
  (Witt.pointedSubgroup ℂ).map (SuperWitt.baseChange ℂ)

def superDiagonal (i : ℕ) : SuperWittGroup ℂ := SuperWitt.baseChange ℂ (diagonalClass i)

theorem super_separated : Separated pointedImage superDiagonal := by
  intro i s
  obtain ⟨σ,h⟩ := detect i s
  let f := superFP (σ.trans σ)
  have eq (x : WittGroup ℂ) : f (SuperWitt.baseChange ℂ x) = fp (σ.trans σ) x :=
    DFunLike.congr_fun (superFP_baseChange (σ.trans σ)) x
  refine ⟨f,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [AddMonoidHom.mem_ker,eq]
    exact pointed_ker σ hx
  · simpa only [superDiagonal,eq] using h

theorem distinct_super_sums :
    Function.Injective fun s : Finset ℕ =>
      QuotientAddGroup.mk' pointedImage (∑ i ∈ s, superDiagonal i) :=
  super_separated.sums

end CatLib.WZW.TypeB
