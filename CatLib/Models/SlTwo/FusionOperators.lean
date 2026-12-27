/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:21:47 +08:00
-/
module

public import CatLib.Modular.OperatorRepresentation
public import CatLib.Models.SlTwo.HandleBlocks
public import CatLib.Models.SlTwo.TorusParameter

/-! # The fundamental fusion matrix and its diagonal determine the SU(2) action
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2
open CategoryTheory Matrix FusionCenter Matrix.ProjGenLinGroup
open scoped Classical MatrixGroups
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k : ℕ}
attribute [local instance] torusLabels
local notation "I" => SimpleClass (SU2 k)
local notation "N" => labelMatrix (C := SU2 k) ℂ
local notation "r" => RecouplingData.ribbon (data k)
local notation "H" => hopfDiagonal ℂ r
local notation "P" => onOperators (AlgEquiv.refl : Matrix I I ℂ ≃ₐ[ℂ] Matrix I I ℂ)

/-- The path recursion holds for the matrices of the actual tensor product. -/
theorem labelMatrix_succ (n : ℕ) (h : n+2 ≤ k) :
    N (labels k ⟨n+1,by omega⟩) * N (labels k ⟨1,by omega⟩) =
      N (labels k ⟨n,by omega⟩) + N (labels k ⟨n+2,by omega⟩) := by
  let a : Weight k := ⟨n+1,by omega⟩
  let b : Weight k := ⟨1,by omega⟩
  let c : Weight k := ⟨n,by omega⟩
  let d : Weight k := ⟨n+2,by omega⟩
  have eq := congrArg (Nat.castRingHom ℂ).mapMatrix
    (fusionMatrix_mul_eq_sum ℂ (labels k a).rep (labels k b).rep)
  rw [map_mul,map_sum,← Equiv.sum_comp (labels k)] at eq
  change N (labels k a) * N (labels k b) = _
  rw [labelMatrix,labelMatrix,eq]
  calc
    _ = ∑ x : Weight k, ((if c = x then N (labels k x) else 0) +
        (if d = x then N (labels k x) else 0)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_nsmul,label_multiplicity]
      dsimp only [a,b]
      rw [fusion_one_right (by omega)]
      simp only [c,d,Fin.ext_iff]
      split_ifs <;> first | omega | simp [labelMatrix]
    _ = _ := by rw [Finset.sum_add_distrib]; simp [c,d]

theorem labelMatrix_mem_adjoin_one (hk : 1 ≤ k) (i : I) :
    N i ∈ Algebra.adjoin ℂ {N (labels k ⟨1,by omega⟩)} := by
  let B := Algebra.adjoin ℂ {N (labels k ⟨1,by omega⟩)}
  have h₁ : N (labels k ⟨1,by omega⟩) ∈ B := Algebra.self_mem_adjoin_singleton _ _
  have h₀ : N (labels k 0) ∈ B := by
    have e : N (labels k 0) = 1 := by
      ext a b
      obtain ⟨a,rfl⟩ := (labels k).surjective a
      obtain ⟨b,rfl⟩ := (labels k).surjective b
      rw [labelMatrix_apply,fusion_zero_left,Matrix.one_apply,Equiv.apply_eq_iff_eq]
      simp [eq_comm]
    rw [e]
    exact B.one_mem
  obtain ⟨⟨n,hn⟩,rfl⟩ := (labels k).surjective i
  change N (labels k ⟨n,hn⟩) ∈ B
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact h₀
    | 1 => exact h₁
    | n+2 =>
      have he := B.mul_mem (ih (n+1) (by omega) (by omega)) h₁
      rw [labelMatrix_succ n (by omega)] at he
      have hs := B.sub_mem he (ih n (by omega) (by omega))
      rwa [add_sub_cancel_left] at hs

/-- The two fundamental operators generate the full matrix algebra at every positive level. -/
theorem adjoin_fundamental (hk : 1 ≤ k) :
    let a := labels k ⟨1,by omega⟩
    Algebra.adjoin ℂ {N a,H a} = ⊤ :=
  adjoin_fusion_pair ℂ r (data k).modular (labelMatrix_mem_adjoin_one hk)

/-- The SU(2) action is characterized by four equations on the two
fundamental operators. The S-generator exchanges them. -/
theorem torusAction_iff_intertwines (hk : 1 ≤ k) (ρ : SL(2,ℤ) →* PGL(I,ℂ)) :
    let a := labels k ⟨1,by omega⟩
    ρ = torusAction k ↔ P (ρ ModularGroup.S) (N a) = H a ∧
      P (ρ ModularGroup.S) (H a) = N a ∧
      P (ρ ModularGroup.T) (N a) = twistedFusionMatrix ℂ r a ∧
      P (ρ ModularGroup.T) (H a) = H a := by
  intro a
  have hs : P (torusAction k ModularGroup.S) (H a) = N a := by
    rw [torusAction,conjugate_hopf_S,label_dual]
  have hf := conjugate_fusion_S ℂ r (data k).modular a
  have ht := conjugate_fusion_T ℂ r (data k).modular a
  have hh := conjugate_hopf_T ℂ r (data k).modular a
  constructor
  · rintro rfl
    exact ⟨hf,hs,ht,hh⟩
  · rintro ⟨u,v,w,z⟩
    apply ModularGroupPresentation.hom_ext
    · apply eq_of_onOperators _ (adjoin_fundamental hk)
      rintro _ (rfl|rfl)
      · exact u.trans hf.symm
      · exact v.trans hs.symm
    · apply eq_of_onOperators _ (adjoin_fundamental hk)
      rintro _ (rfl|rfl)
      · exact w.trans ht.symm
      · exact z.trans hh.symm

/-- At any primitive bracket parameter, transport the two operators
entrywise. The characterization holds for every automorphism taking
the reference parameter to the given one. -/
theorem torusAt_iff_intertwines (hk : 1 ≤ k) {A : ℂˣ} (hA : IsPrimitiveRoot A (4*(k+2)))
    (σ : ℂ ≃ₐ[ℚ] ℂ) (hs : σ (referenceRoot k) = A) (ρ : SL(2,ℤ) →* PGL(I,ℂ)) :
    let a := labels k ⟨1,by omega⟩
    let M := σ.toRingEquiv.mapMatrix (m := I)
    ρ = torusAt hA ↔ P (ρ ModularGroup.S) (M (N a)) = M (H a) ∧
      P (ρ ModularGroup.S) (M (H a)) = M (N a) ∧
      P (ρ ModularGroup.T) (M (N a)) = M (twistedFusionMatrix ℂ r a) ∧
      P (ρ ModularGroup.T) (M (H a)) = M (H a) := by
  let τ := σ.toRingEquiv
  have inv (e : ℂ ≃+* ℂ) (g : PGL(I,ℂ)) :
      ProjGenLinGroup.map e.symm.toRingHom (ProjGenLinGroup.map e.toRingHom g) = g := by
    rw [← MonoidHom.comp_apply,← ProjGenLinGroup.map_comp,
      show e.symm.toRingHom.comp e.toRingHom = RingHom.id ℂ by ext; simp,
      ProjGenLinGroup.map_id,MonoidHom.id_apply]
  have goal : ρ = torusAt hA ↔ (ProjGenLinGroup.map τ.symm.toRingHom).comp ρ = torusAction k := by
    rw [torusAt_eq hA σ hs]
    constructor
    · rintro rfl
      exact MonoidHom.ext fun g => inv τ _
    · intro he
      apply MonoidHom.ext
      intro g
      rw [MonoidHom.comp_apply,← he,MonoidHom.comp_apply]
      exact (inv τ.symm _).symm
  refine goal.trans ((torusAction_iff_intertwines hk _).trans ?_)
  simp only [MonoidHom.comp_apply,onOperators_map_iff τ]
  rfl

end CatLib.SlTwo.SU2
