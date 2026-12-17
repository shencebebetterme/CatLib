/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 06:14:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ThinWindow
public import CatLib.FusionCategory.Frobenius.PacketCodimension

/-! # Expanding fixed vectors at the dimension threshold -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n r : ℕ} {S : Finset ℕ}
    {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "T" => bothEnds (S := S) n r
local notation "F" => delta (homogeneous β)
local notation "v" => (fun i => (x i,(1 : ℂ)))

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

/-- A twist of rank at least two fills the available codimension.
Its kernel is spanned by the primitives away from its endpoints. -/
theorem expand_kernel (size : 6 ≤ S.card) (dim : finrank ℂ B + 1 ≤ S.card)
    {i j : S} (ne : i ≠ j) (rank : ¬ Thin (F i j))
    {u : B × ℂ} (hu : F i j u = 0) :
    ∃ c : S → ℂ, (∑ k, c k • v k) = u ∧ c i = 0 ∧ c j = 0 := by
  let L := (Finset.univ.erase i).erase j
  let t : ↥L → S := Subtype.val
  have inj : Function.Injective t := Subtype.val_injective
  have miss (a : S) (ha : a = i ∨ a = j) : a ∉ Set.range t := by
    rintro ⟨k,rfl⟩
    have h := k.property
    simp only [L,Finset.mem_erase] at h
    exact ha.elim h.2.1 h.1
  have li := independent_omissions B w.level w.ok size w.irr β w.localize w.fail x
    w.omitMark t inj (miss i (.inl rfl))
  change LinearIndependent ℂ (v ∘ t) at li
  have h : Submodule.span ℂ (Set.range (v ∘ t)) = LinearMap.ker (F i j) := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Submodule.span_le]
      rintro _ ⟨k,rfl⟩
      exact w.support _ _ _ (fun e => miss i (.inl rfl) ⟨k,e⟩) (fun e => miss j (.inr rfl) ⟨k,e⟩)
    rw [finrank_span_eq_card li,Fintype.card_coe,show L.card = S.card - 1 - 1 by
      simp only [L,Finset.card_erase_of_mem (show j ∈ Finset.univ.erase i by simp [ne.symm]),
        Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_coe]]
    have a := LinearMap.finrank_range_add_finrank_ker (F i j)
    rw [finrank_prod,finrank_self] at a
    unfold Thin at rank
    omega
  obtain ⟨d,e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (show u ∈ Submodule.span ℂ (Set.range (v ∘ t)) by rw [h]; exact hu)
  let c := Function.extend t d (fun _ => 0)
  have off (k) (hk : k ∉ Set.range t) : c k = 0 := Function.extend_apply' d (fun _ => 0) k hk
  refine ⟨c,?_,off i (miss i (.inl rfl)),off j (miss j (.inr rfl))⟩
  rw [← e]
  symm
  refine Fintype.sum_of_injective t inj _ _ ?_ ?_
  · intro k hk
    rw [off k hk,zero_smul]
  intro k
  rw [show c (t k) = d k from inj.extend_apply _ _ _]
  rfl

omit [FiniteDimensional ℂ B] in
theorem propagate {c : S → ℂ} {u : B × ℂ} (eq : (∑ k, c k • v k) = u)
    {i j : S} (fixed : F i j u = 0) (hit : F i j (v i) ≠ 0) (zero : c j = 0) : c i = 0 := by
  rw [← eq,map_sum,Finset.sum_eq_single i,map_smul] at fixed
  · exact (smul_eq_zero.mp fixed).resolve_right hit
  · intro k _ h
    by_cases e : k = j
    · rw [e,zero,zero_smul,map_zero]
    rw [map_smul,w.support _ _ _ h e,smul_zero]
  simp

theorem bridge {c : S → ℂ} {u : B × ℂ} (eq : (∑ k, c k • v k) = u)
    {y j z m p q : S} (e : Extension n r y j z m p q)
    (short : F y j (v y) ≠ 0) (fixed : F y j u = 0) (long : F y z u = 0)
    (zero : c z = 0) : c y = 0 := by
  by_contra hy
  apply hy
  refine w.propagate eq long ?_ zero
  apply e.long_of_kill w.level w.ok w.size w.irr β w.localize w.fail v w.support _ short
  intro k hk
  have a : (F y k * F y j) (∑ i, c i • v i) = 0 := by
    rw [eq,End.mul_apply,fixed,map_zero]
  rw [map_sum,Finset.sum_eq_single y,map_smul] at a
  · exact (smul_eq_zero.mp a).resolve_left hy
  · intro i _ h
    rw [map_smul]
    by_cases b : i = j
    · rw [(w.rules.touch _ _ _).eq,End.mul_apply,w.support _ _ _ h
        (b ▸ (e.out k hk).2.1.symm),map_zero,smul_zero]
    rw [End.mul_apply,w.support _ _ _ h b,map_zero,smul_zero]
  simp

end WindowWitness
end CatLib.Frobenius.External.Chord
