/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:05:50 +08:00
-/
module

public import CatLib.LieTheory.HighestWeight.SlTwoStrings
public import Mathlib.Algebra.Lie.Weights.RootSystem
public import CatLib.LieTheory.RootSlTwo
public import CatLib.LieTheory.CompleteReducibility

/-! # Integral ordinary weights and the Cartan decomposition -/

@[expose] public section

namespace CatLib.LieTheory

open LieAlgebra LieModule
variable {K L V : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    [FiniteDimensional K V] {h e f : L}
/-- On a finite-dimensional representation of a spanning sl₂ triple the integral eigenspaces of h span. A nonzero complementary submodule would contain a primitive vector. -/
theorem slTwo_integral_eigenspaces_span (t : IsSl2Triple h e f)
    (span : ∀ x : L, ∃ a b c : K, x = a • e + b • f + c • h) :
    (⨆ k : ℤ, (toEnd K L V h).eigenspace (k : K)) = ⊤ := by
  let E := fun k : ℤ ↦ (toEnd K L V h).eigenspace (k : K)
  let S := iSup E
  have step {x : L} {d : ℤ} (hd : ⁅h,x⁆ = (d : K) • x) (v : V) (hv : v ∈ S) : ⁅x,v⁆ ∈ S := by
    refine Submodule.iSup_induction E (motive := fun y ↦ ⁅x,y⁆ ∈ S) hv ?_ ?_ ?_
    · intro k y hy
      apply le_iSup E (d+k)
      apply Module.End.mem_eigenspace_iff.mpr
      have hk : ⁅h,y⁆ = (k:K) • y := Module.End.mem_eigenspace_iff.mp hy
      change ⁅h,⁅x,y⁆⁆ = _
      rw [leibniz_lie,hd,hk,lie_smul,smul_lie,← add_smul,Int.cast_add]
    · simp
    · intro v w hv hw; rw [lie_add]; exact S.add_mem hv hw
  let N : LieSubmodule K L V := {
    toSubmodule := S
    lie_mem := by
      intro x y hy
      obtain ⟨a,b,c,rfl⟩ := span x
      simp only [add_lie,smul_lie]
      apply S.add_mem (S.add_mem (S.smul_mem a ?_) (S.smul_mem b ?_)) (S.smul_mem c ?_)
      · exact step (d := 2) (by simpa using t.lie_h_e_smul K) y hy
      · exact step (d := -2) (by simpa using t.lie_lie_smul_f K) y hy
      · exact step (d := 0) (by simp) y hy }
  have : IsSimple K L := isSimple_of_spanning_slTwoTriple t span
  have := weyl_complete_reducibility K L V
  obtain ⟨C,hc⟩ := exists_isCompl N
  suffices C = ⊥ by
    have htop := hc.sup_eq_top
    rw [this, sup_bot_eq] at htop
    exact congrArg LieSubmodule.toSubmodule htop
  by_contra hn
  have := (LieSubmodule.nontrivial_iff_ne_bot K L V).mpr hn
  obtain ⟨μ,v,hv,hp⟩ := t.exists_hasPrimitiveVectorWith (R := K) (M := C)
  obtain ⟨n,rfl⟩ := hp.exists_nat
  have hmem : (v : V) ∈ N := le_iSup E (n : ℤ)
    (Module.End.mem_eigenspace_iff.mpr (by simpa using congrArg Subtype.val hp.lie_h))
  have hm : (v : V) ∈ N ⊓ C := ⟨hmem,v.property⟩
  rw [hc.inf_eq_bot] at hm
  exact hv (Subtype.ext hm)

/-- Inside a larger Lie algebra, restriction to the subalgebra of the triple keeps the
Cartan operator unchanged. Its integral eigenspaces span the original module. -/
theorem slTwo_integral_eigenspaces_span_of_triple (t : IsSl2Triple h e f) :
    (⨆ k : ℤ, (toEnd K L V h).eigenspace (k : K)) = ⊤ := by
  let G := t.toLieSubalgebra K
  have mem (a b c : K) : a • e + b • f + c • h ∈ G :=
    IsSl2Triple.mem_toLieSubalgebra_iff.mpr ⟨a,b,c,by rw [t.lie_e_f]⟩
  let h' : G := ⟨h, by simpa using mem 0 0 1⟩
  let e' : G := ⟨e, by simpa using mem 1 0 0⟩
  let f' : G := ⟨f, by simpa using mem 0 1 0⟩
  have t' : IsSl2Triple h' e' f' := ⟨fun hz ↦ t.h_ne_zero (congrArg Subtype.val hz),
    Subtype.ext t.lie_e_f, Subtype.ext t.lie_h_e_nsmul, Subtype.ext t.lie_h_f_nsmul⟩
  apply slTwo_integral_eigenspaces_span (V := V) t'
  intro x
  obtain ⟨a,b,c,eq⟩ := IsSl2Triple.mem_toLieSubalgebra_iff.mp x.property
  exact ⟨a,b,c,Subtype.ext (by simpa [t.lie_e_f] using eq)⟩

/-- Every eigenvalue of the Cartan element of an sl₂ triple is an integer. -/
theorem slTwo_eigenvalue_integral (t : IsSl2Triple h e f) {q : K} (hq : (toEnd K L V h).HasEigenvalue q) :
    ∃ k : ℤ, (k : K) = q := by
  by_contra! contra
  let F := toEnd K L V h
  have hd := F.eigenspaces_iSupIndep q
  have le : (⨆ k : ℤ, F.eigenspace (k : K)) ≤ ⨆ x, ⨆ (_ : x ≠ q), F.eigenspace x :=
    iSup_le fun k ↦ le_iSup_of_le (k : K) (le_iSup_of_le (contra k) le_rfl)
  have ht := hd.mono_right le
  rw [show (⨆ k : ℤ, F.eigenspace (k : K)) = ⊤ from slTwo_integral_eigenspaces_span_of_triple t,
    disjoint_top] at ht
  exact hq ht

/-- Each ordinary weight of a representation takes an integral value on every coroot. -/
theorem ordinaryWeight_coroot_integral [IsKilling K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
    {α : Weight K H L} (hα : α.IsNonZero) {χ : H → K} {v : V} (hv : v ≠ 0)
    (hw : v ∈ weightSpace V χ) : ∃ k : ℤ, (k : K) = χ (IsKilling.coroot α) := by
  obtain ⟨h,e,f,t,he,hf⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
  obtain rfl := t.h_eq_coroot hα he hf
  apply slTwo_eigenvalue_integral (V := V) t
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
  exact ⟨Module.End.mem_eigenspace_iff.mpr ((mem_weightSpace _ _).mp hw _), hv⟩

/-- The ordinary Cartan weight spaces span every finite-dimensional representation of a
semisimple Lie algebra. It suffices to diagonalize each coroot separately, since the
coroots span the Cartan. -/
theorem iSup_ordinaryCartanWeights_eq_top [IsKilling K L] (H : LieSubalgebra K L)
    [H.IsCartanSubalgebra] : (⨆ χ : H → K, weightSpace V χ) = ⊤ := by
  apply top_unique
  rw [← iSup_genWeightSpace_eq_top' K H V]
  apply iSup_le
  intro χ
  apply le_iSup_of_le (χ : H → K)
  intro v hv
  apply (mem_weightSpace _ _).mpr
  let D : Submodule K H := {
    carrier := {x | ⁅x,v⁆ = χ x • v}
    zero_mem' := by simp
    add_mem' := by intro x y hx hy; change ⁅x+y,v⁆ = χ (x+y) • v; rw [add_lie,hx,hy,map_add,add_smul]
    smul_mem' := by intro a x hx; change ⁅a • x,v⁆ = χ (a • x) • v; rw [smul_lie,hx,map_smul,smul_eq_mul,mul_smul] }
  have all : ⊤ ≤ D := by
    rw [← RootPairing.IsRootSystem.span_coroot_eq_top (P := IsKilling.rootSystem H)]
    apply Submodule.span_le.mpr
    rintro _ ⟨α,rfl⟩
    obtain ⟨h,e,f,t,he,hf⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero (H.isNonZero_coe_root α)
    obtain rfl := t.h_eq_coroot (H.isNonZero_coe_root α) he hf
    let cor := IsKilling.coroot α.val
    let F := toEnd K H V cor
    have ei : (⨆ q : K, F.eigenspace q) = ⊤ := by
      apply top_unique
      rw [← slTwo_integral_eigenspaces_span_of_triple (V := V) t]
      exact iSup_le fun k ↦ le_iSup (fun q : K ↦ F.eigenspace q) (k : K)
    have eq : (fun q : K ↦ F.eigenspace q) = F.maxGenEigenspace :=
      ((F.independent_genEigenspace ⊤).le_iff_eq_of_iSup_eq_top ei).mp
        (fun _ ↦ Module.End.eigenspace_le_maxGenEigenspace)
    have hm : v ∈ F.maxGenEigenspace (χ cor) := genWeightSpace_le_genWeightSpaceOf V cor χ hv
    rw [← congrFun eq (χ cor)] at hm
    exact Module.End.mem_eigenspace_iff.mp hm
  exact fun h ↦ all (Submodule.mem_top : h ∈ ⊤)
end CatLib.LieTheory
