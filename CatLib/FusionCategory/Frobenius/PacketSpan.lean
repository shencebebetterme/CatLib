/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:42:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketIntersection

/-! # Bounds on the sum of the images of the packet motions -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {n r : ℕ} {S : Finset ℕ}
    {p q : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
variable {W : Type} [AddCommGroup W] [Module ℂ W]


variable {B} {b : cocycles₁ B} {x : S → B}
    [FiniteDimensional ℂ B] (w : WindowWitness B b x) (pq : Gap p q)
    {c : S} (qc : Gap q c) (first : ∀ i : S, p ≤ i)
    [FiniteDimensional ℂ W] (M : S → End ℂ W)

def active (p q : S) := (Finset.univ.erase p).erase q
def total (p q : S) (M : S → End ℂ W) :=
  (active p q).sup fun i => LinearMap.range (M i - 1)

omit [FiniteDimensional ℂ W] in
theorem image_le {i : S} (ip : i ≠ p) (iq : i ≠ q) :
    LinearMap.range (M i - 1) ≤ total p q M :=
  Finset.le_sup (f := fun j => LinearMap.range (M j - 1)) (by simp [active,ip,iq])

private theorem union_bound {ι : Type} (A : Finset ι) (F : ι → Submodule ℂ W)
    (Z : Submodule ℂ W) (d t : ℕ) (lower : d ≤ finrank ℂ Z)
    (le : ∀ i ∈ A, Z ≤ F i) (upper : ∀ i ∈ A, finrank ℂ (F i) ≤ d + t) :
    finrank ℂ ↥(A.sup F) ≤ d + A.card * t := by
  induction A using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; simp
  | @insert i A hi ih =>
    have ub := upper i (Finset.mem_insert_self _ _)
    rw [Finset.sup_insert,Finset.card_insert_of_notMem hi,Nat.add_mul,one_mul]
    rcases A.eq_empty_or_nonempty with e|⟨k,hk⟩
    · subst A
      rw [Finset.sup_empty,sup_eq_left.mpr bot_le]
      simpa using ub
    have sub : Z ≤ F i ⊓ A.sup F :=
      le_inf (le i (by simp)) ((le k (Finset.mem_insert_of_mem hk)).trans (Finset.le_sup hk))
    have lb := lower.trans (Submodule.finrank_mono sub)
    have h := ih (fun j hj => le j (Finset.mem_insert_of_mem hj))
      (fun j hj => upper j (Finset.mem_insert_of_mem hj))
    have := Submodule.finrank_sup_add_finrank_inf_eq (F i) (A.sup F)
    omega

include w pq

/-- A retraction onto the sum of the active images preserves all
intertwining maps, even if the target operators obey no relations. -/
theorem total_lower :
    (S.card - 3) * finrank ℂ (intertwining B p q M) ≤ finrank ℂ (total p q M) := by
  let A := total p q M
  obtain ⟨π,hπ⟩ := A.subtype.exists_leftInverse_of_injective A.ker_subtype
  let P : S → End ℂ A := fun i => π.comp ((M i).comp A.subtype)
  have fixes (f : intertwining B p q M) (v : B) : A.subtype (π (f.val v)) = f.val v := by
    let u : A := ⟨f.val v,range_le w pq M A (fun _ ip iq => image_le M ip iq) f ⟨v,rfl⟩⟩
    exact congrArg A.subtype (DFunLike.congr_fun hπ u)
  let G : intertwining B p q M →ₗ[ℂ] (B →ₗ[ℂ] A) := {
    toFun f := π.comp f.val
    map_add' _ _ := by ext v; simp
    map_smul' _ _ := by ext v; simp }
  have mem (f) : G f ∈ intertwining B p q P := by
    intro i v
    change π (f.val (B.ρ (D i) v)) = π (M i (A.subtype (π (f.val v))))
    rw [fixes,f.property i]
  have inj : Function.Injective (G.codRestrict _ mem) := by
    intro f g e
    apply Subtype.ext
    ext v
    have h : π (f.val v) = π (g.val v) := DFunLike.congr_fun (congrArg Subtype.val e) v
    rw [← fixes f v,h,fixes]
  exact (Nat.mul_le_mul_left _ (LinearMap.finrank_le_finrank_of_injective inj)).trans
    (bound w (.inl pq) P)

include qc first

theorem total_upper :
    let d := finrank ℂ (intertwining B p q M)
    finrank ℂ (total p q M) ≤ d + (S.card - 2) * (finrank ℂ W - (S.card - 3) * d) := by
  intro d
  have card : (active p q).card = S.card - 2 := by
    unfold active
    rw [Finset.card_erase_of_mem (by simp [pq.lt.ne']),Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Fintype.card_coe]
    omega
  rw [← card]
  refine union_bound (active p q) (fun i => LinearMap.range (M i - 1)) _ d _ (common_bound w pq qc first M) ?_ ?_
  · intro i hi
    simp only [active,Finset.mem_erase] at hi
    exact iInf_le_of_le i (iInf_le_of_le hi.2.1 (iInf_le_of_le hi.1 le_rfl))
  intro i hi
  simp only [active,Finset.mem_erase] at hi
  have h := (motion_bounds w (.inl pq) M hi.2.1 hi.1).2
  have sz := w.size
  rw [show S.card - 3 = S.card - 4 + 1 by omega,Nat.succ_mul]
  unfold d
  omega

/-- The equality case of the single-chart multiplicity bound cannot
occur in the first packet. -/
theorem strict (pos : 0 < finrank ℂ (intertwining B p q M)) :
    (S.card - 3) * finrank ℂ (intertwining B p q M) < finrank ℂ W := by
  have lo := total_lower w pq M
  have hi := total_upper w pq qc first M
  dsimp only at hi
  by_contra! bad
  rw [Nat.sub_eq_zero_of_le bad,mul_zero,add_zero] at hi
  have sz := w.size
  have h := Nat.mul_lt_mul_of_pos_right (show 1 < S.card - 3 by omega) pos
  rw [one_mul] at h
  exact h.not_ge (lo.trans hi)

end CatLib.Frobenius.External.Chord.PacketTest
