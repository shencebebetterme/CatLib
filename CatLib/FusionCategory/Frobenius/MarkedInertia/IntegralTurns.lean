/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:53:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.TurnImages

/-! # A fixed integral direction for each nontrivial disk twist
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open CatLib.PlaneConfiguration PathGeometry Travel Topology
open Shrinking Filter
open scoped unitInterval
variable {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))} {Q : Type} [Group Q]
    {m : ℕ} {V : ValuationSubring ℂ} {k : Type} [Field k]
    {j : k →+* IsLocalRing.ResidueField V}
    {A : Set (Fin n)} {a : Ordered n} {u : Punctured}
    {v : Fin n → k} {s : k}
open ArtinBraid hiding block
open BraidPadding Sphere Motion ColoredBraid MulOpposite
variable {ι : Type*} {w : Fin n → ι} {T : Reading (Colored (colorPerm w)) Q}
  (hn : 0 < n)

theorem many_points (h : Separated a A 0) (ne : braid (turn h) ≠ 1) : 1 < A.ncard := by
  by_contra! small
  rcases Nat.eq_zero_or_pos A.ncard with e|e
  · have : A = ∅ := (Set.ncard_eq_zero (Set.toFinite A)).mp e
    subst A
    exact ne (turn_empty h)
  obtain ⟨_,g,e⟩ := turn_block h (d := 0) (by omega)
  apply ne
  rw [e,show blockHalf n 0 0 = 1 from rfl,one_pow,mul_one,mul_inv_cancel]

theorem integral_turn {b : GroupOn n} (h : DiskTwist b) (ne : b ≠ 1) :
    ∃ (s : Equiv.Perm (Fin n)) (A : Set (Fin n)) (e : Edge n)
      (ha : Separated (relabel s (origin n).val) A 0)
      (p : Path (origin n).val (relabel s (origin n).val)), diff e ∈ vanishing A ∧
        braid ((p.trans (turn ha)).trans p.symm) = b := by
  obtain ⟨d,g,e⟩ := (based_disk h).resolve_left ne
  obtain ⟨s,p,rfl⟩ := connecting g
  let a := relabel s (origin n).val
  let A := s ⁻¹' block n 0 d
  have ha : Separated a A 0 := fun i hi j hj => first_separated n d (s i) hi (s j) hj
  have eq : braid ((p.trans (turn ha)).trans p.symm) = b := by
    rw [braid_trans,braid_trans,inverse_path,e]
    congr 2
    apply braid_ext
    intro t
    rw [← sort_relabel (turn (first_separated n d) t) s]
    apply congrArg sort
    apply Subtype.ext
    funext i
    change swivel a A 0 _ i = swivel (origin n).val (block n 0 d) 0 _ (s i)
    by_cases hi : s i ∈ block n 0 d
    · rw [swivel_of_mem _ (show i ∈ A from hi),swivel_of_mem _ hi]
      rfl
    rw [swivel_of_notMem _ (show i ∉ A from hi),swivel_of_notMem _ hi]
    rfl
  have nt : braid (turn ha) ≠ 1 := by
    intro t
    apply ne
    rw [← eq,braid_trans,braid_trans,inverse_path,t,mul_one,mul_inv_cancel]
  obtain ⟨i,j,hi,hj,t⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp (many_points ha nt)
  exact ⟨s,A,⟨(i,j),t⟩,ha,p,(vanishing_iff _).mpr ⟨hi,hj⟩,eq⟩


def IntegralTurn (b : stabilizer w) (perm₀ : Equiv.Perm (Fin n)) (A : Set (Fin n)) (e : Edge n) : Prop :=
  diff e ∈ vanishing A ∧ ∃ (ha : Separated (relabel perm₀ (origin n).val) A 0)
    (p : Path (origin n).val (relabel perm₀ (origin n).val)), basedMotion w p ha = b

theorem choose_turn (b : stabilizer w) (tw : b ∈ twists (stabilizer w)) (ne : b ≠ 1) :
    ∃ perm₀ A e, IntegralTurn b perm₀ A e := by
  obtain ⟨perm₀,A,e,h,p,m,t⟩ := integral_turn tw fun f => ne (Subtype.ext f)
  exact ⟨perm₀,A,e,m,h,p,Subtype.ext ((coloredLoop_braid _ _).trans t)⟩

variable (k) in
def numbered (perm₀ : Equiv.Perm (Fin n)) (i : Fin n) : k := (perm₀ i).val + 1

variable {p : ℕ} [CharP k p] {perm₀ : Equiv.Perm (Fin n)} {e : Edge n}

theorem numbered_cluster (large : n < p) (perm₀ : Equiv.Perm (Fin n)) (A : Set (Fin n)) :
    Cluster A (numbered k perm₀) 1 := by
  have f : Injective (numbered k perm₀) := by
    intro i j h
    exact perm₀.injective (Fin.ext (CharP.natCast_injOn_Iio k p
      ((perm₀ i).isLt.trans large) ((perm₀ j).isLt.trans large) (add_right_cancel h)))
  refine ⟨f.injOn,f.injOn,fun i _ => ?_,one_ne_zero⟩
  rw [numbered,← Nat.cast_succ]
  exact fun e => Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _)
    (lt_of_le_of_lt (perm₀ i).isLt large) ((CharP.cast_eq_zero_iff k p _).mp e)

theorem IntegralTurn.read {b : stabilizer w} (t : IntegralTurn b perm₀ A e)
    (large : n < p) (j : k →+* IsLocalRing.ResidueField V) :
    ∃ (a : Space n) (γ : Path a a),
      ShrinksTo V j (vanishing A) (terms A (numbered k perm₀) 1) γ ∧ Once γ (diff e) ∧
        IsConj (walk T (γ.map (forget _).continuous)) (braidImage hn T b) := by
  obtain ⟨m,h,p,rfl⟩ := t
  have val (i) : Reduces j ((relabel perm₀ (origin n).val).val i) (numbered k perm₀ i) := by
    refine ⟨((perm₀ i).val:V) + 1,?_,by simp [numbered]⟩
    change _ = ((perm₀ i).val:ℂ) + 1
    simp
  exact ⟨_,turned hn h unit,turn_shrinks_to hn h (numbered_cluster large perm₀ A) val (Reduces.one j),
    turn_once hn h m,basedMotion_image hn p h⟩

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
