/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:37:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketChart
public import CatLib.FusionCategory.Frobenius.WindowWitness
public import CatLib.FusionCategory.Frobenius.ResidualBlock

/-! # An additional primitive from the exchanged order of packets -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open ArtinBraid Sphere Disk Disk.Intervals Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ} {p q c : S}
local notation "T" => bothEnds (S := S) n r
local notation "D" => packetStep (S := S) n r p q

private theorem conjugated_face (size : 5 ≤ S.card)
    (a : GroupOn n) {R E : Finset ℕ} (valid : R ⊆ Finset.Icc 1 n) (card : R.card = S.card)
    (le : E ⊆ R) (lt : E.card < R.card) :
    ∃ f : OrderedFace n S, orderedMoving r a E ≤ f.branch r := by
  obtain ⟨i,hi,j,hj,ij,x,y,h⟩ := common_branch (S := R) (by omega) E lt
  refine ⟨⟨a,R,i,j,valid,card,hi,hj,ij,x,y⟩,?_⟩
  change orderedMoving r a E ≤ orderedMoving r a (inner R i j) ⊔ orderedMoving r a (outer R i j)
  have mono (P : Finset ℕ) (sub : E ⊆ P) : orderedMoving r a E ≤ orderedMoving r a P := by
    apply Subgroup.closure_mono
    rintro _ ⟨u,hu,v,hv,e,rfl⟩
    exact ⟨u,sub hu,v,sub hv,e,rfl⟩
  rcases h with h|h
  · exact (mono _ (fun u hu => Finset.mem_filter.mpr ⟨le hu,h u (le hu) hu⟩)).trans le_sup_left
  exact (mono _ (fun u hu => Finset.mem_filter.mpr ⟨le hu,h u (le hu) hu⟩)).trans le_sup_right

def exchangeBraid (n : ℕ) (p q c : S) :=
  (cross (strand n) p.val (c.val-q.val) (q.val-p.val))⁻¹

def shiftedMark (p q c : S) := p.val + (c.val-q.val)

private theorem in_exchange (ok : S ⊆ Finset.Icc 1 n) (pq : p < q) (qc : q < c)
    {E : Finset ℕ} (valid : E ⊆ Finset.Icc 1 n) (hs : shiftedMark p q c ∈ E)
    (hc : c.val ∈ E) {i : S} (hi : i.val ∈ E) (ci : c < i) :
    ((T p c)⁻¹ * D i * T q c).val ∈ orderedMoving r (exchangeBraid n p q c) E := by
  have a : p.val < q.val := pq
  have b : q.val < c.val := qc
  have d : c.val < i.val := ci
  have t := (Finset.mem_Icc.mp (ok i.property)).2
  let A := exchangeBraid n p q c
  let K := orderedMoving r A E
  let H := ((K.comap (projection r (endpointPerm n).ker)).map (endpointPerm n).ker.subtype)
  let L := H.comap (MulAut.conj A).toMonoidHom
  have cover : Covers (strand n) L E :=
    (moving_le_iff K A (fun u h => (Finset.mem_Icc.mp (valid h)).2)).mp le_rfl
  let l := q.val-p.val
  let m := c.val-q.val
  let z := i.val-c.val
  have eq : p.val + m + l = c.val := by unfold l m; omega
  have hx : Intervals.residual (strand n) (p.val+m) l 0 z ∈ L := by
    unfold Intervals.residual
    simp only [Nat.add_zero,Nat.zero_add,eq,show twist (strand n) c.val 0 = 1 from rfl,mul_one]
    have f := cover _ hs _ hc (by change p.val + m ≤ c.val; omega)
    have g := cover _ hs _ hi (by change p.val + m ≤ i.val; omega)
    change twist _ (p.val+m) (c.val-(p.val+m)) ∈ L at f
    change twist _ (p.val+m) (i.val-(p.val+m)) ∈ L at g
    rw [show c.val-(p.val+m) = l by omega] at f
    rw [show i.val-(p.val+m) = l+z by unfold z; omega] at g
    exact L.mul_mem (L.mul_mem (L.inv_mem f) g) (L.inv_mem (cover _ hc _ hi d.le))
  have hy : Intervals.residual (strand n) p.val l m z ∈ H := by
    rw [residual_left (strand_artin n) _ _ _ _ (by unfold z; omega)]
    change A * Intervals.residual (strand n) (p.val+m) l 0 z * A⁻¹ ∈ H at hx
    unfold A exchangeBraid at hx
    rw [inv_inv] at hx
    exact hx
  let P := (between n p c)⁻¹ * (between n p i * (between n q i)⁻¹) * between n q c
  have he : P.val = Intervals.residual (strand n) p.val l m z := by
    simp only [P,Subgroup.coe_mul,Subgroup.coe_inv,between_val (show p.val < c.val by omega)
      (show c.val ≤ n by omega),between_val (show p.val < i.val by omega) t,
      between_val (show q.val < i.val by omega) t,between_val b (show c.val ≤ n by omega)]
    unfold Intervals.residual
    rw [show p.val+l = q.val by unfold l; omega,show l+m = c.val-p.val by unfold l m; omega,
      show c.val-p.val+z = i.val-p.val by unfold z; omega,
      show m+z = i.val-q.val by unfold m z; omega]
    simp only [m,mul_assoc]
  obtain ⟨u,hu,e⟩ := hy
  have ep : u = P := Subtype.ext (e.trans he.symm)
  subst u
  have hp : projection r _ P ∈ K := hu
  simp only [P,map_mul,map_inv] at hp
  rw [packetStep,both_swap n r i p,both_swap n r i q]
  simp only [Subgroup.coe_mul,Subgroup.coe_inv,both_lt (pq.trans qc),
    both_lt (pq.trans (qc.trans ci)),both_lt (qc.trans ci),both_lt qc,edge_val _ _ (pq.trans qc),
    edge_val _ _ (pq.trans (qc.trans ci)),edge_val _ _ (qc.trans ci),edge_val _ _ qc,reorder_one]
  exact hp

private theorem tail_in_exchange (ok : S ⊆ Finset.Icc 1 n) (pq : p < q) (qc : q < c)
    {E : Finset ℕ} {a d : S} (ha : a.val ∈ E) (hd : d.val ∈ E) (ca : c ≤ a) (ad : a < d) :
    (T a d).val ∈ orderedMoving r (exchangeBraid n p q c) E := by
  have bound := (Finset.mem_Icc.mp (ok d.property)).2
  have l : a.val < d.val := ad
  have dis : Commute (exchangeBraid n p q c) (between n a d).val := by
    rw [between_val l bound]
    have : p.val < q.val := pq
    have : q.val < c.val := qc
    have : c.val ≤ a.val := ca
    exact (cross_far_twist (strand_artin n) p.val (c.val-q.val) (q.val-p.val)
      a.val (d.val-a.val) (by omega) (by omega)).inv_left
  have e : reorderPure (exchangeBraid n p q c) (between n a d) = between n a d := by
    apply Subtype.ext
    change exchangeBraid n p q c * (between n a d).val * (exchangeBraid n p q c)⁻¹ = _
    rw [dis.eq,mul_inv_cancel_right]
  rw [both_lt ad,edge_val _ _ ad,reorder_one]
  refine Subgroup.subset_closure ⟨a.val,ha,d.val,hd,l,?_⟩
  exact congrArg (projection r _) e

variable {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)}
    {b : cocycles₁ B} {x : S → B}

private theorem prim_on_ratios (w : WindowWitness B b x)
    (pq : Gap p q) (qc : Gap q c) (first : ∀ a : S, p ≤ a) :
    ∃ v : B, (∀ i : S, i ≠ p → i ≠ q → (T p c)⁻¹ * D i * T q c ∈ fixesNegative b v) ∧
      ∀ a d : S, c ≤ a → a < d → T a d ∈ fixesNegative b v := by
  let U := (S.erase p.val).erase q.val
  let t := shiftedMark p q c
  let E := insert t U
  let R := insert p.val E
  have ge (i : S) (ip : i ≠ p) (iq : i ≠ q) : c ≤ i := by
    have := first i
    have := pq.out i
    have := qc.out i
    grind
  have all (a : ℕ) (ha : a ∈ U) : c.val ≤ a ∧ a ∈ S := by
    obtain ⟨nq,h⟩ := Finset.mem_erase.mp ha
    obtain ⟨np,h⟩ := Finset.mem_erase.mp h
    exact ⟨ge ⟨a,h⟩ (fun e => np (congrArg Subtype.val e)) (fun e => nq (congrArg Subtype.val e)),h⟩
  have a : p.val < q.val := pq.lt
  have d : q.val < c.val := qc.lt
  have mid : p.val < t ∧ t < c.val := by unfold t shiftedMark; omega
  have miss : t ∉ U := fun h => mid.2.not_ge (all _ h).1
  have non : p.val ∉ E := by
    intro h
    rcases Finset.mem_insert.mp h with e|e
    · exact mid.1.ne e
    have := (all _ e).1
    omega
  have valid : R ⊆ Finset.Icc 1 n := by
    intro y hy
    rcases Finset.mem_insert.mp hy with e|e
    · exact e.symm ▸ w.ok p.property
    rcases Finset.mem_insert.mp e with h|h
    · have := Finset.mem_Icc.mp (w.ok p.property)
      have := Finset.mem_Icc.mp (w.ok c.property)
      exact Finset.mem_Icc.mpr (by omega)
    exact w.ok (all _ h).2
  have lt : E.card < R.card := by unfold R; rw [Finset.card_insert_of_notMem non]; omega
  have card : R.card = S.card := by
    have := w.size
    unfold R E U
    rw [Finset.card_insert_of_notMem non,Finset.card_insert_of_notMem miss,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨a.ne',q.property⟩),
      Finset.card_erase_of_mem p.property]
    omega
  have mem (i : S) (h : c ≤ i) : i.val ∈ E := by
    have : c.val ≤ i.val := h
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by omega,
      Finset.mem_erase.mpr ⟨by omega,i.property⟩⟩)
  have sub : E ⊆ R := Finset.subset_insert _ _
  obtain ⟨f,hf⟩ := conjugated_face (r := r) w.size (exchangeBraid n p q c) valid card sub lt
  obtain ⟨v,hv⟩ := w.localize f
  refine ⟨v,fun i ip iq => ?_,fun a d ca ad => ?_⟩
  case refine_2 =>
    exact hv ⟨_,hf (tail_in_exchange w.ok pq.lt qc.lt (mem a ca) (mem d (ca.trans ad.le)) ca ad)⟩
  rcases (ge i ip iq).eq_or_lt with e|ci
  · subst i
    rw [packetStep,both_swap n r c p,both_swap n r c q,← mul_assoc,inv_mul_cancel,one_mul,
      inv_mul_cancel]
    exact Subgroup.one_mem _
  exact hv ⟨_,hf (in_exchange w.ok pq.lt qc.lt (sub.trans valid) (Finset.mem_insert_self _ _)
    (mem c le_rfl) (mem i ci.le) ci)⟩

/-- Both points of the exchange are affine fixed points for every twist
whose endpoints are among the remaining marks. -/
theorem common_pair (w : WindowWitness B b x)
    (pq : Gap p q) (qc : Gap q c) (first : ∀ a : S, p ≤ a) :
    ∃ y z : B, (∀ i : S, i ≠ p → i ≠ q → transform b (D i) y = z) ∧
      ∀ a d : S, q < a → a < d → transform b (T a d) y = y ∧ transform b (T a d) z = z := by
  obtain ⟨v,hv,tail⟩ := prim_on_ratios w pq qc first
  have fix (a d : S) (qa : q < a) (ad : a < d) (k : S) (kc : k < c) :
      transform b (T a d) (transform b (T k c) v) = transform b (T k c) v := by
    have ca : c ≤ a := (qc.out a).resolve_left qa.not_ge
    have comm : Commute (T a d) (T k c) :=
      commute_of_separated w.ok (by unfold Separated; grind)
    have e : B.ρ (T a d) v - v = b (T a d) := tail a d ca ad
    have f : transform b (T a d) v = v := by
      change B.ρ (T a d) v - b (T a d) = v
      rw [← e,sub_sub_cancel]
    rw [← Equiv.Perm.mul_apply,(comm.map (transform b)).eq,Equiv.Perm.mul_apply,f]
  refine ⟨transform b (T q c) v,transform b (T p c) v,fun i ip iq => ?_,
    fun a d qa ad => ⟨fix a d qa ad q qc.lt,fix a d qa ad p (pq.lt.trans qc.lt)⟩⟩
  let u := (T p c)⁻¹ * D i * T q c
  have h : B.ρ u v - v = b u := hv i ip iq
  have e : transform b u v = v := by
    change B.ρ u v - b u = v
    rw [← h,sub_sub_cancel]
  unfold u at e
  rw [map_mul,map_mul,map_inv,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply] at e
  exact (Equiv.symm_apply_eq _).mp e

/-- For the first pair, there is a single point that all active generators
send to the same image. The primitive comes from the exchanged chart. -/
theorem common_motion (w : WindowWitness B b x)
    (pq : Gap p q) (qc : Gap q c) (first : ∀ a : S, p ≤ a) :
    ∃ y z : B, ∀ i : S, i ≠ p → i ≠ q → transform b (D i) y = z := by
  obtain ⟨y,z,h,_⟩ := common_pair w pq qc first
  exact ⟨y,z,h⟩

end CatLib.Frobenius.External.Chord.PacketTest
