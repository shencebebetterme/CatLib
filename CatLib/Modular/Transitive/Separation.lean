/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:12:30 +08:00
-/
module

public import CatLib.Modular.Transitive.Local
public import CatLib.Modular.Transitive.Residues

/-! # Vacuum separation and irreducibility criteria for modular data -/

@[expose] public section
noncomputable section
namespace CatLib.TranslationSpectrum
open Matrix Module
open scoped MatrixGroups Classical
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "V" => I → ℂ
local notation "π" => ProjGenLinGroup.mk
local notation "sc" => GeneralLinearGroup.scalar I

variable {N : ℕ}

variable {ρ : SL(2,ZMod N) →* PGL(I,ℂ)} {S T : GL I ℂ} {f : I → ℂ}

namespace System
variable [NeZero N] (h : System ρ S T f)
include h

theorem vacuum (sf : Squarefree N) {i j : I} (hi : f i = 1) (hj : f j = 1) : i = j := by
  obtain ⟨X,a,⟨v,hv,e⟩,nz,ev⟩ := h.transit i j (hi.trans hj.symm)
  have q := signs sf h.odd (Quiet ρ T) Quiet.one (fun _ _ => Quiet.mul)
    (fun p m hp hm => h.local_sign hp hm (Nat.coprime_of_squarefree_mul (hm ▸ sf))) v hv
  obtain ⟨c,eq⟩ := q.scalar e
  let x : V := Pi.single j 1
  have fixed : act T x = x := by
    funext k
    have d := h.entry 1 x k
    rw [pow_one,pow_one] at d
    rw [d]
    by_cases e : k = j
    · rw [e,hj,one_mul]
    simp [x,e]
  by_contra ne
  have bad := ev x
  rw [eq x fixed] at bad
  simp [x,ne] at bad
  exact nz bad.symm

end System

theorem isolate (U : Submodule ℂ (V)) (hf : Function.Injective f)
    (st : ∀ x ∈ U, (fun i => f i * x i) ∈ U)
    {x : I → ℂ} (hx : x ∈ U) {i : I} (ne : x i ≠ 0) :
    (Pi.single i 1 : I → ℂ) ∈ U := by
  have aux (s : Finset I) (hi : i ∉ s) :
      ∃ y ∈ U, y i ≠ 0 ∧ ∀ j ∈ s, y j = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x,hx,ne,by simp⟩
    | @insert j s _ ih =>
      rw [Finset.mem_insert,not_or] at hi
      obtain ⟨y,hy,n,zero⟩ := ih hi.2
      refine ⟨_,U.sub_mem (st y hy) (U.smul_mem (f j) hy),?_,?_⟩
      · simpa only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← sub_mul] using
          (mul_ne_zero (sub_ne_zero.mpr (hf.ne hi.1)) n)
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl|hk
        · simp
        simp [zero k hk]
  obtain ⟨y,hy,ny,e⟩ := aux (Finset.univ.erase i) (by simp)
  have eq : Pi.single i 1 = (y i)⁻¹ • y := by
    funext j
    by_cases h : j = i
    · simp [h,ny]
    simp [h,e j (by simp [h])]
  rw [eq]
  exact U.smul_mem _ hy

theorem irreducible (hf : Function.Injective f) (S : Matrix I I ℂ) (nz : ∀ i j, S i j ≠ 0)
    (U : Submodule ℂ (V)) (st : ∀ x ∈ U, (fun i => f i * x i) ∈ U)
    (ss : ∀ x ∈ U, S *ᵥ x ∈ U) : U = ⊥ ∨ U = ⊤ := by
  by_cases h : U = ⊥
  · exact Or.inl h
  obtain ⟨x,hx,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨i,ni⟩ := Function.ne_iff.mp ne
  have y := ss _ (isolate U hf st hx ni)
  have standard (j : I) : (Pi.single j 1 : I → ℂ) ∈ U :=
    isolate U hf st y (by simp [mulVec_single,nz])
  right
  apply top_unique
  intro v _
  have eq : v = ∑ j : I, v j • (Pi.single j 1 : I → ℂ) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [eq]
  exact U.sum_mem (fun j _ => U.smul_mem _ (standard j))

end CatLib.TranslationSpectrum
