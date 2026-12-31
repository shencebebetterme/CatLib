/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:08:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ReplacePacketCut

/-! # Lifting both signs of an adjacent exchange through strand deletion -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Association.Blocks
open ArtinBraid BraidPadding Disk Disk.Intervals Disk.Cuts Sphere External Function
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 470000

variable {n m i j k l d r : ℕ}

namespace Division
variable (p : Division n m)

theorem positive (h : j+2 ≤ m) (u : p.cut j = i) (v : p.cut (j+1) = i+l)
    (w : p.cut (j+2) = i+l+d) (r : ℕ) :
    ∃ q, Moves r p q (roll (strand n) i l d) (strand m j) := by
  have hn : i+l+d ≤ n := w ▸ p.bound h
  let a := roll (strand n) i l d
  let b := p.mask.act a
  have ext : ∀ k, k ≤ p.cut j ∨ p.cut (j+2) ≤ k → b.count k = p.mask.count k := by
    rw [u,w]
    exact fun _ z => roll_out _ hn z
  have x : p.mask.count i = j := u ▸ p.count j (by omega)
  have y : p.mask.count (i+l) = j+1 := v ▸ p.count _ (by omega)
  have z : p.mask.count (i+l+d) = j+2 := w ▸ p.count _ h
  have mid : b.count (i+d) = j+1 := by
    have e := roll_middle p.mask hn
    change b.count (i+d) + _ = _ at e
    omega
  obtain ⟨q,s,t⟩ := p.replace h b _ ext mid
  refine ⟨q,s.symm,cut_swap p.mask hn x y z,?_⟩
  rw [← p.moving,← q.moving,p.rest_cover h,v,t]
  exact exchange_moving r (u ▸ p.left_mem h) (w ▸ p.right_mem h)
    (fun _ k => by rw [← w,← u]; exact p.apart h k)
    (fun _ k => p.all_bound (Finset.mem_erase.mp k).2)

theorem negative (h : j+2 ≤ m) (u : p.cut j = i) (v : p.cut (j+1) = i+d)
    (w : p.cut (j+2) = i+l+d) (r : ℕ) :
    ∃ q, Moves r p q (roll (strand n) i l d)⁻¹ (strand m j)⁻¹ := by
  have hn : i+l+d ≤ n := w ▸ p.bound h
  let a := roll (strand n) i l d
  let b := p.mask.act a⁻¹
  have act : b.act a = p.mask := by
    rw [show b = p.mask.act a⁻¹ from rfl,← Mask.act_mul,mul_inv_cancel,Mask.act_one]
  have ext : ∀ k, k ≤ p.cut j ∨ p.cut (j+2) ≤ k → b.count k = p.mask.count k := by
    rw [u,w,← act]
    exact fun _ z => (roll_out b hn z).symm
  have x : b.count i = j := by rw [← u,ext _ (.inl le_rfl),p.count _ (by omega)]
  have z : b.count (i+l+d) = j+2 := by rw [← w,ext _ (.inr le_rfl),p.count _ h]
  have mid : b.count (i+l) = j+1 := by
    have e := roll_middle b hn
    change (b.act a).count (i+d) + _ = _ at e
    rw [act,← v,p.count _ (by omega)] at e
    omega
  obtain ⟨q,s,t⟩ := p.replace h b _ ext mid
  refine ⟨q,Moves.inv (b := a) (p := q) (q := p) ?_⟩
  constructor
  · rw [s]; exact act
  · rw [s]; exact cut_swap b hn x mid z
  rw [← q.moving,← p.moving,t,p.rest_cover h,v]
  exact exchange_moving r (u ▸ p.left_mem h) (w ▸ p.right_mem h)
    (fun _ k => by rw [← w,← u]; exact p.apart h k)
    (fun _ k => p.all_bound (Finset.mem_erase.mp k).2)

theorem adjacent (j : Fin (m-1)) (r : ℕ) :
    (∃ q b, Moves r p q b (generator m j)) ∧
      ∃ q b, Moves r p q b (generator m j)⁻¹ := by
  have h : j.val + 2 ≤ m := by omega
  have a := p.lt (Nat.lt_succ_self j.val) (by omega)
  have c := p.lt (Nat.lt_succ_self (j.val+1)) h
  change p.cut j < p.cut (j.val+1) at a
  change p.cut (j.val+1) < p.cut (j.val+2) at c
  let l := p.cut (j.val+1) - p.cut j
  let d := p.cut (j.val+2) - p.cut (j.val+1)
  have v : p.cut (j.val+1) = p.cut j + l := by unfold l; omega
  have w : p.cut (j.val+2) = p.cut j + l + d := by unfold d; omega
  obtain ⟨q,s⟩ := p.positive h rfl v w r
  obtain ⟨q',s'⟩ := p.negative (l := d) h rfl v (by omega) r
  rw [strand,dite_eq_left (by omega),show (⟨j.val,by omega⟩ : Fin (m-1)) = j from rfl] at s s'
  exact ⟨⟨q,_,s⟩,q',_,s'⟩

end Division

end CatLib.Frobenius.Growth.Association.Blocks
