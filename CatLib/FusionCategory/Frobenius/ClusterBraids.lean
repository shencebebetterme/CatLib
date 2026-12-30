/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 17:47:05 +08:00
-/
module

public import CatLib.BraidGroup.Configuration.BlockRotation
public import CatLib.BraidGroup.Configuration.ClusterTransport
public import CatLib.FusionCategory.Frobenius.PathCoordinates

/-! # Artin classes of round collisions

Use the chosen arms for path transport only to pick a representative of
a conjugacy class. The first-block enumeration below adapts
exists_equiv_mem_iff_lt_ncard from constantterm/gln, commit
9924a353b78b2920c20fdf585ae0e302d6206451,
AnabelianGeometry/GrothendieckTeichmuller/GroupTheory/ArtinCoxeter/ArtinPart02.lean
(Apache-2.0, see LICENSES/gln).
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius

open PlaneConfiguration PathGeometry MulOpposite Equiv
open ArtinBraid hiding block
open scoped unitInterval

theorem PathGeometry.Transport.along_ext {X G : Type} [TopologicalSpace X] [Group G]
    (T : Transport X G) {a b a' b' : X} {p : Path a b} {q : Path a' b'}
    (h : ∀ t, p t = q t) : T.along p = T.along q := by
  have e : a = a' := by simpa using h 0
  have e' : b = b' := by simpa using h 1
  subst a' b'
  rw [show p = q from Path.ext (funext h)]

namespace Motion
variable {n : ℕ} {a b z : Ordered n}

local instance unordered_connected (n : ℕ) : PathConnectedSpace (Unordered n) :=
  unorderedPathConnected n

/-- The Artin coordinate of a path after forgetting the labels.
Connecting arms go to the fixed real base configuration. -/
def braid (p : Path a b) : GroupOn n :=
  (artinLoops n).symm (op ((Transport.based (base n)).along (p.map continuous_sort)))

theorem braid_ext {a' b' : Ordered n} {p : Path a b} {q : Path a' b'}
    (h : ∀ t, sort (p t) = sort (q t)) : braid p = braid q := by
  unfold braid
  rw [(Transport.based (base n)).along_ext (p := p.map continuous_sort)
    (q := q.map continuous_sort) h]

theorem braid_homotopic {p q : Path a b} (h : p.Homotopic q) : braid p = braid q := by
  unfold braid
  rw [(Transport.based (base n)).along_homotopic (h.map ⟨sort, continuous_sort⟩)]

@[simp] theorem braid_refl (a : Ordered n) : braid (Path.refl a) = 1 := by
  unfold braid
  change (artinLoops n).symm (op ((Transport.based (base n)).along (Path.refl (sort a)))) = _
  simp

@[simp] theorem braid_trans (p : Path a b) (q : Path b z) :
    braid (p.trans q) = braid p * braid q := by
  simp [braid,Path.map_trans]

theorem braid_square {p : Path a a} {q : Path b b} {r : Path a b}
    (h : Fills r q p r) : braid p = braid r * braid q * (braid r)⁻¹ := by
  apply eq_mul_inv_of_mul_eq
  rw [← braid_trans,← braid_trans]
  exact braid_homotopic h.homotopic.symm

theorem braid_origin (p : Path (origin n).val (origin n).val) :
    artinLoops n (braid p) = loop (projectPath p) := by
  rw [braid,MulEquiv.apply_symm_apply, (Transport.based (base n)).along_ext
    (p := p.map continuous_sort) (q := projectPath p) (fun _ => rfl), Transport.based_loop]
  rfl

theorem turn_conjugate {A : Set (Fin n)} {c d : ℂ} (ha : Separated a A c)
    (hb : Separated b A d) :
    ∃ g : GroupOn n, braid (turn ha) = g * braid (turn hb) * g⁻¹ := by
  obtain ⟨p,z,h⟩ := ha.join hb
  refine ⟨braid p,braid_square (r := p) ?_⟩
  let F (t : I × I) := turn (h t.1) t.2
  have hf : Continuous F := by
    exact (continuous_swivel A (p.continuous.comp continuous_fst) (z.continuous.comp continuous_fst)
      (continuous_circuit.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  refine ⟨⟨F,hf⟩,fun t => (turn (h t)).source, ?_, ?_,fun t => (turn (h t)).target⟩
  · intro t
    apply Subtype.ext
    exact show swivel (p 1) A (z 1) (circuit t) = _ by simp [turn_val]
  · intro t
    apply Subtype.ext
    exact show swivel (p 0) A (z 0) (circuit t) = _ by simp [turn_val]

private theorem enumeration (A : Set (Fin n)) :
    A.ncard ≤ n ∧ ∃ f : Perm (Fin n), ∀ i, i ∈ A ↔ (f i).val < A.ncard := by
  classical
  have h : Fintype.card A = A.ncard := by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have h' : Fintype.card {i // i ∉ A} = n - A.ncard := by
    rw [Fintype.card_subtype_compl, h, Fintype.card_fin]
  have hn : A.ncard ≤ n := by
    rw [← h]
    exact (Fintype.card_subtype_le _).trans (Fintype.card_fin n).le
  let f := (Equiv.sumCompl (· ∈ A)).symm.trans
    ((Equiv.sumCongr (Fintype.equivFinOfCardEq h) (Fintype.equivFinOfCardEq h')).trans
      (finSumFinEquiv.trans (finCongr (show A.ncard + (n - A.ncard) = n by omega))))
  refine ⟨hn, f, fun i => ?_⟩
  by_cases hi : i ∈ A
  · simp only [f, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos (p := (· ∈ A)) hi,
      Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast,
      Fin.val_castAdd]
    exact ⟨fun _ => Fin.is_lt _, fun _ => hi⟩
  · simp only [f, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg (p := (· ∈ A)) hi,
      Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
      Fin.val_natAdd]
    exact ⟨fun h => absurd h hi, fun h => by omega⟩

theorem turn_empty {c : ℂ} (ha : Separated a ∅ c) : braid (turn ha) = 1 := by
  rw [← braid_refl a]
  apply braid_ext
  intro t
  apply congrArg sort
  exact Subtype.ext (funext fun i => swivel_of_notMem _ (Set.notMem_empty i))

/-- The positive class depends, up to conjugacy, only on how many points
turn. In particular the singleton gives the neutral braid. -/
theorem turn_block {A : Set (Fin n)} {c : ℂ} (ha : Separated a A c) {d : ℕ}
    (hd : A.ncard = d+1) :
    d < n ∧ ∃ g : GroupOn n, braid (turn ha) = g * blockHalf n 0 d ^ 2 * g⁻¹ := by
  obtain ⟨hn,f,hf⟩ := enumeration A
  have hh : 0 + d < n := by omega
  have he (i : Fin n) : i ∈ A ↔ f i ∈ block n 0 d := by
    rw [hf,hd]
    simp [block]
  let b := relabel f (origin n).val
  have hb : Separated b A (center 0 d) := by
    intro i hi j hj
    exact block_separated n 0 d (f i) ((he i).mp hi) (f j) (mt (he j).mpr hj)
  have heq : braid (turn hb) = braid (turn (block_separated n 0 d)) := by
    apply braid_ext
    intro t
    rw [← sort_relabel (turn (block_separated n 0 d) t) f]
    apply congrArg sort
    apply Subtype.ext
    funext i
    change swivel b A _ _ i = swivel (origin n).val (block n 0 d) _ _ (f i)
    by_cases hi : i ∈ A
    · rw [swivel_of_mem _ hi,swivel_of_mem _ ((he i).mp hi)]
      rfl
    · rw [swivel_of_notMem _ hi,swivel_of_notMem _ (mt (he i).mpr hi)]
      rfl
  obtain ⟨g,h⟩ := turn_conjugate ha hb
  have e := (artinLoops n).injective ((braid_origin _).trans (block_turn hh))
  exact ⟨by omega,g,by rw [h,heq,e]⟩

end Motion
end CatLib.Frobenius
