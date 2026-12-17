/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:21:46 +08:00
-/
module

public import CatLib.Modular.WZW.CharacterEvaluation
public import CatLib.Modular.WZW.ProbeSpan

/-! # Generating Weyl orbit sums by simple character probes

A downward closed family of highest weights spans the corresponding Weyl
orbit sums as functions on all dominant evaluation points. The argument
only uses weight bounds, hence applies at singular points too.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open Finset QuantumGroup.Lusztig
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable (t : DynkinType) (k : ℕ)
local notation "L" => t.levelForm.lattice
local notation "V" => (Fin t.rank → ℕ) → ℂ

/-- The sum over the whole Weyl group, including stabilizer multiplicities. -/
def orbitProbe (x : L) : V := fun b => ∑ w, t.probePhase k b (t.onLattice w x)

theorem orbitProbe_onLattice (w : t.WeylGroup) (x : L) :
    t.orbitProbe k (t.onLattice w x) = t.orbitProbe k x := by
  funext b
  exact Fintype.sum_equiv (Equiv.mulRight w) _ _ fun _ => rfl

theorem sum_orbitProbe (Y : t.TypeOneModules k) [Fintype Y.obj.Index] :
    ∑ i, t.orbitProbe k (t.dynkinCoordinates.symm (Y.obj.p.degree i)) =
      (Fintype.card t.WeylGroup : ℂ) • t.probeValue k Y := by
  funext b
  rw [Finset.sum_apply, Pi.smul_apply, Nat.cast_smul_eq_nsmul ℂ]
  simp only [orbitProbe]
  rw [sum_comm]
  simp_rw [t.sum_onLattice k Y.obj Y.property _ (t.probePhase k b)]
  rw [sum_const, card_univ,t.probeValue_eq]

theorem mem_of_summands {J : Type} [Fintype J] (S : Submodule ℂ (V))
    (f : J → V) (hf : ∑ i, f i ∈ S) (v : V) (hv : ∃ i, f i = v)
    (h : ∀ i, f i ∉ S → f i = v) : v ∈ S := by
  by_contra hn
  let s := univ.filter fun i => f i ∉ S
  obtain ⟨j,hj⟩ := hv
  have hs : s.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ _,hj.symm ▸ hn⟩⟩
  have hc : (s.card : ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
  apply hn
  apply (S.smul_mem_iff hc).mp
  rw [Nat.cast_smul_eq_nsmul, ← sum_const]
  have hm : ∑ i ∈ s, f i ∈ S := by
    rw [← sum_filter_add_sum_filter_not (s := univ) (p := fun i => f i ∉ S)] at hf
    exact (S.add_mem_iff_left (S.sum_mem (fun i hi => not_not.mp (mem_filter.mp hi).2))).mp hf
  exact (show ∑ i ∈ s, f i = ∑ _i ∈ s, v from
    sum_congr rfl fun i hi => h i (mem_filter.mp hi).2) ▸ hm

/-- Recover orbit sums on any family closed under taking dominant weights
of the simple modules in the family. -/
theorem orbitProbe_mem_of_closed (S : Submodule ℂ (V)) (P : Weight t k → Prop)
    (hp : ∀ b, P b → t.probeValue k b.integrableModule ∈ S)
    (down : ∀ b, P b → ∀ c : Weight t k, ∀ i : b.alcoveModule.Index,
      b.alcoveModule.p.degree i = c.degree → t.height c.degree < t.height b.degree → P c)
    (a : Weight t k) (ha : P a) :
    t.orbitProbe k a.vector ∈ S := by
  have aux (m : ℕ) (b : Weight t k) (hl : P b) (hb : t.height b.degree ≤ m) :
      t.orbitProbe k b.vector ∈ S := by
    induction m using Nat.strong_induction_on generalizing b with
    | h m ih =>
      let Y := b.integrableModule
      let := Y.obj.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ Y.obj.obj.V)
      let μ := fun i => t.dynkinCoordinates.symm (Y.obj.p.degree i)
      apply t.mem_of_summands S (fun i => t.orbitProbe k (μ i))
      · rw [show (∑ i, t.orbitProbe k (μ i)) = _ from t.sum_orbitProbe k Y]
        exact S.smul_mem _ (hp b hl)
      · obtain ⟨i,hi⟩ := degree_of_proj Y b.alcoveVector_highest.proj b.alcoveVector_highest.ne_zero
        exact ⟨i,by dsimp [μ]; rw [hi]; rfl⟩
      · intro i hi
        obtain ⟨w,hd,-⟩ := t.dominant_representative (μ i)
        let z := t.onLattice w (μ i)
        rw [← t.orbitProbe_onLattice k w (μ i)] at hi ⊢
        obtain ⟨e,he⟩ := t.onLattice_word_exists k Y.obj Y.property w
        have hy := he i
        have hn := (map_ne_zero_iff e e.injective).mpr (Y.obj.p.basis.ne_zero i)
        let u := fun i => (t.dynkinCoordinates z i).toNat
        have hu : (fun i => (u i : ℤ)) = t.dynkinCoordinates z :=
          funext fun i => Int.toNat_of_nonneg (hd i)
        have hu' := b.level_bound b.alcoveVector_highest hy hn
        change t.signedLevel (t.dynkinCoordinates z) ≤ t.signedLevel (fun i => (b.val i : ℤ)) at hu'
        rw [← hu,t.signedLevel_cast,t.signedLevel_cast,Int.ofNat_le] at hu'
        let c : Weight t k := ⟨u,hu'.trans b.property⟩
        have heq : c.vector = z := (congrArg t.dynkinCoordinates.symm hu).trans
          (t.dynkinCoordinates.symm_apply_apply _)
        by_cases ht : t.height b.degree ≤ t.height (t.dynkinCoordinates z)
        · have eq := b.eq_of_height_ge b.alcoveVector_highest hy hn ht
          have ez : b.vector = z := (congrArg t.dynkinCoordinates.symm eq).trans
            (t.dynkinCoordinates.symm_apply_apply _)
          exact congrArg _ ez.symm
        have lt : t.height c.degree < t.height b.degree := by
          rw [show c.degree = _ from hu]
          exact lt_of_not_ge ht
        have nn : 0 ≤ t.height c.degree := t.height_nonneg _ (fun i => Int.natCast_nonneg _)
        rw [show t.onLattice w (μ i) = _ from heq.symm] at hi
        obtain ⟨j,hj⟩ := degree_of_proj Y hy hn
        have hc := down b hl c j (hj.trans hu.symm) lt
        exact (hi (ih (t.height c.degree).toNat (by omega) c hc (by omega))).elim
  exact aux (t.height a.degree).toNat a ha (by omega)

/-- Inductively recover an orbit sum if all probes of lower height and
of no larger level are already available. -/
theorem orbitProbe_mem (S : Submodule ℂ (V)) (a : Weight t k)
    (hp : ∀ b : Weight t k, t.level b.val ≤ t.level a.val → t.height b.degree ≤ t.height a.degree →
      t.probeValue k b.integrableModule ∈ S) :
    t.orbitProbe k a.vector ∈ S := by
  refine t.orbitProbe_mem_of_closed k S
    (fun b => t.level b.val ≤ t.level a.val ∧ t.height b.degree ≤ t.height a.degree)
    (fun b hb => hp b hb.1 hb.2) ?_ a ⟨le_rfl,le_rfl⟩
  intro b hb c i he lt
  refine ⟨le_trans ?_ hb.1,lt.le.trans hb.2⟩
  have hl : t.signedLevel (b.alcoveModule.p.degree i) ≤ (t.level b.val : ℤ) := b.integrable_level i
  rw [he] at hl
  change t.signedLevel (fun i => (c.val i : ℤ)) ≤ (t.level b.val : ℤ) at hl
  rw [t.signedLevel_cast] at hl
  exact_mod_cast hl

end CatLib.WZW.DynkinType
