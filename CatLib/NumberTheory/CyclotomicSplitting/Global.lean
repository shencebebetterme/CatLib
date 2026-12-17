/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:11:31 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicSplitting.Support
public import CatLib.NumberTheory.CyclotomicSplitting.Degree
import Lib.ClassField.Global.AlbertBrauerHasseNoether

/-! # Cyclotomic splitting over number fields

Every continuous Brauer class of a number field dies over some cyclotomic
extension. Apply Albert–Brauer–Hasse–Noether after adjoining roots of
unity of explicitly controlled orders at the exceptional finite places.
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicSplitting

open DiscreteModule Subgroup NumberField

variable {K Γ : Type} [Field K] [NumberField K] [Algebra K Ω]
    [Group Γ] [TopologicalSpace Γ] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]

private lemma split_at_places (α : (unitsModule Γ).H2) {d : ℕ} (hd : 0 < d)
    (kill : d • α = 0) (S : Finset (FinPlace K))
    (support : ∀ v ∉ S, ∀ A : ClosurePlace, IsPlaceOver A v →
      (unitsModule Γ).resH2 (decompGroup Γ A) α = 0)
    {N : ℕ} [NeZero N] (cond : ∀ v ∈ S, v.q ^ d - 1 ∣ N)
    (U : OpenSubgroup Γ) [U.1.Normal] (fixed : ∀ g ∈ U, cycCharMod Ω N g = 1)
    {A : ClosurePlace} {v : FinPlace K} (h : IsPlaceOver A v) :
    (unitsModule U.1).resH2 (decompGroup U.1 A) ((unitsModule Γ).resH2 U.1 α) = 0 := by
  apply (unitsModule Γ).resH2_swap (U := U.1) (V := decompGroup Γ A)
  by_cases hv : v ∈ S
  · let D := decompGroup Γ A
    let W : OpenSubgroup D := ⟨U.1.subgroupOf D, U.2.preimage_val⟩
    have : W.1.Normal := inferInstanceAs (U.1.subgroupOf D).Normal
    have : IsLocalGalois D (fixedFieldOf D) A := (h.decompGroup_spec Γ).1
    refine local_split (N := N) W hd ?_ (fun g hg => fixed g hg)
      ((unitsModule Γ).resH2 D α) ?_
    · rw [(h.decompGroup_spec Γ).2.1]
      exact cond v hv
    · simpa only [map_nsmul, map_zero] using! congrArg ((unitsModule Γ).resH2 D) kill
  · rw [support v hv A h, map_zero]

/-- Cyclotomic splitting of a continuous class in H²(Γ, Ωˣ).
At each exceptional finite place v the conductor contains qᵈ−1,
where q is the residue cardinal and d annihilates the class.
The factor 3 rules out real places in the extension. -/
theorem cyclotomic_split (α : (unitsModule Γ).H2) :
    ∃ N : ℕ, ∃ _ : NeZero N,
      (unitsModule Γ).resH2 (cycCharMod Ω N).ker α = 0 := by
  classical
  obtain ⟨V, hV⟩ := open_split α
  let d := V.1.index
  have hd : 0 < d := Nat.pos_of_ne_zero (by simp [d])
  have kill : d • α = 0 := index_smul_eq_zero_of_resH2 V hV
  have bad : {v : FinPlace K | ¬ ∀ A : ClosurePlace, IsPlaceOver A v →
      (unitsModule Γ).resH2 (decompGroup Γ A) α = 0}.Finite := finite_support α
  let S := bad.toFinset
  have support (v : FinPlace K) (hv : v ∉ S) :
      ∀ A : ClosurePlace, IsPlaceOver A v → (unitsModule Γ).resH2 (decompGroup Γ A) α = 0 :=
    by simpa [S] using hv
  let N := 3 * ∏ v ∈ S, (v.q ^ d - 1)
  have : NeZero N := ⟨mul_ne_zero (by decide)
    (Finset.prod_ne_zero_iff.mpr fun v _ => (Nat.sub_pos_of_lt
      (Nat.one_lt_pow hd.ne' v.one_lt_q)).ne')⟩
  have cond (v : FinPlace K) (hv : v ∈ S) : v.q ^ d - 1 ∣ N :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hv) _
  let U : OpenSubgroup Γ :=
    ⟨(cycCharMod Ω N).ker, isOpen_ker_cycCharMod.1⟩
  have : U.1.Normal := inferInstanceAs (cycCharMod (Γ := Γ) Ω N).ker.Normal
  let β := (unitsModule Γ).resH2 U.1 α
  obtain ⟨W, hW⟩ := open_split (Γ := U.1) β
  refine ⟨N, inferInstance, albert_brauer_hasse_noether β ?_ W ?_ hW⟩
  · intro A v h
    exact split_at_places α hd kill S support cond U (fun _ h => h) h.isPlaceOver_below
  · intro c hc
    have eq : cycCharMod Ω 3 c.1 = 1 :=
      cycCharMod_eq_one_of_dvd (N := N) (dvd_mul_right 3 _) c.2
    have neg : cycCharMod Ω 3 c.1 = -1 :=
      IsComplexConj.cycCharMod_eq_neg_one (c := c.1) hc
    nomatch neg.symm.trans eq

end CatLib.CyclotomicSplitting
