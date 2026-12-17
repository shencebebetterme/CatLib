/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:59:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutTranslate
public import CatLib.FusionCategory.Frobenius.CutFour
public import CatLib.FusionCategory.Frobenius.DiskStandard
public import CatLib.FusionCategory.Frobenius.FourFrames

/-! # The two overlapping intervals are the four-point generators -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Cuts
open ArtinBraid Intervals Sphere BraidPadding ColoredBraid Boundary
open groupCohomology TwistQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I : Type*} {n : ℕ} (r : ℕ) (w : Fin n → I) (a : GroupOn n)


variable {K : Type} {m l j k : ℕ} (τ : K ≃ I)

theorem split_word {K : Type*} (v : Fin (m+l) → K) :
    ∃ (u : Fin m → K) (z : Fin l → K), concat u z = v := by
  induction l with
  | zero => exact ⟨v,Fin.elim0,rfl⟩
  | succ l ih =>
    obtain ⟨u,z,h⟩ := ih (v ∘ Fin.succ)
    refine ⟨u,append z (v 0),?_⟩
    change append (concat u (append z (v 0) ∘ Fin.succ)) (v 0) = _
    rw [show append z (v 0) ∘ Fin.succ = z from by funext i; simp [append],h]
    exact funext (fun i => Fin.cases (by simp [append]) (fun t => by simp [append]) i)

theorem split_four (v : Fin (m+l+j+k) → I) :
    ∃ (b : Fin m → K) (c : Fin l → K) (d : Fin j → K) (e : Fin k → K),
      τ ∘ joined b c d e = v := by
  obtain ⟨u,e,h⟩ := split_word (τ.symm ∘ v)
  obtain ⟨y,d,hd⟩ := split_word u
  obtain ⟨b,c,hb⟩ := split_word y
  exact ⟨b,c,d,e,by rw [joined,hb,hd,h,← Function.comp_assoc,τ.self_comp_symm,Function.id_comp]⟩

variable {r w}

theorem loop_images {w : Fin (m+l+j+k) → I} (a : GroupOn (m+l+j+k))
    (p : Fin m → K) (q : Fin l → K) (d : Fin j → K) (e : Fin k → K)
    (ha : (τ ∘ joined p q d e) ∘ endpointPerm _ a⁻¹ = w)
    (hm : 0 < m) (hl : 0 < l) (hj : 0 < j) :
    let f := slice r τ p q d e (Order.braid _ a⁻¹ ha)
    f (Four.zero r) = loop r w a k (k+j+l) ∧
    f (Four.one r) = loop r w a (k+j) (m+l+j+k) := by
  let o : Order w (τ ∘ joined p q d e) := .braid _ a⁻¹ ha
  obtain ⟨z,y⟩ := (endpoints_iff r τ p q d e o _).mp (slice_endpoints r τ p q d e o)
  have left : toColored r τ p q d e o (atZero p q d e) = loop r w a k (k+j+l) := by
    apply congrArg (projection r (stabilizer w))
    apply Subtype.ext
    change (a⁻¹)⁻¹ * loopZero m l j k * (a⁻¹)⁻¹⁻¹ =
      a * (between _ k (k+j+l)).val * a⁻¹
    rw [inv_inv,zero_interval,between_val (by omega) (by omega),show k+j+l-k = j+l by omega]
  have right : toColored r τ p q d e o (atOne p q d e) = loop r w a (k+j) (m+l+j+k) := by
    apply congrArg (projection r (stabilizer w))
    apply Subtype.ext
    change (a⁻¹)⁻¹ * loopOne m l j k * (a⁻¹)⁻¹⁻¹ =
      a * (between _ (k+j) (m+l+j+k)).val * a⁻¹
    rw [inv_inv,one_interval,between_val (by omega) (by omega),
      show m+l+j+k-(k+j) = l+m by omega]
  exact ⟨z.trans left,y.trans right⟩

private theorem braid_form {u : Fin n → I} (o : Order w u) :
    ∃ (a : GroupOn n) (h : u ∘ endpointPerm _ a⁻¹ = w), o = .braid _ a⁻¹ h := by
  cases o with
  | braid u a h =>
    refine ⟨a⁻¹,by rwa [inv_inv],?_⟩
    simp only [inv_inv]

private theorem lengths {u : Fin m → I} (o : Order w u) : n = m := by
  cases o; rfl

theorem positions (p : Fin m → K) (q : Fin l → K) (d : Fin j → K) (e : Fin k → K)
    (hm : 0 < m) (hl : 0 < l) (hj : 0 < j) (hk : 0 < k)
    (o : Order w (τ ∘ joined p q d e)) :
    ∃ (a : GroupOn n) (i j k : ℕ), 0 < i ∧ i < j ∧ j < k ∧ k < n ∧
      slice r τ p q d e o (Four.zero r) = loop r w a i k ∧
      slice r τ p q d e o (Four.one r) = loop r w a j n := by
  obtain rfl := lengths o
  obtain ⟨a,h,rfl⟩ := braid_form o
  exact ⟨a,k,k+j,k+j+l,hk,by omega,by omega,by omega,loop_images τ a p q d e h hm hl hj⟩

theorem end_pair {w : Fin (m+l+j+k) → I} (a : GroupOn (m+l+j+k))
    {A : Rep.{0} ℂ (Colored r w)} (b : cocycles₁ A)
    (test : AllSlices τ r b) (hm : 0 < m) (hl : 0 < l) (hj : 0 < j) (hk : 0 < k) :
    ∃ x, loop r w a k (k+j+l) ∈ fixesNegative b x ∧
      loop r w a (k+j) (m+l+j+k) ∈ fixesNegative b x := by
  obtain ⟨p,q,d,e,eq⟩ := split_four τ (m := m) (l := l) (j := j) (k := k) (w ∘ endpointPerm _ a)
  have ha : (τ ∘ joined p q d e) ∘ endpointPerm _ a⁻¹ = w := by
    rw [eq]; exact matching_inverse (u := w ∘ endpointPerm _ a) rfl
  let o : Order w (τ ∘ joined p q d e) := .braid _ a⁻¹ ha
  have h := (Four.along_iff b _).mp (test p q d e hm hl hj hk o)
  obtain ⟨z,y⟩ := loop_images (r := r) τ a p q d e ha hm hl hj
  unfold o at h
  rwa [z,y] at h

theorem pairs {A : Rep.{0} ℂ (Colored r w)} (b : cocycles₁ A)
    (test : AllSlices τ r b) : Pairs b := by
  have edge (a : GroupOn n) (i j k : ℕ) (hi : 0 < i) (ij : i < j) (jk : j < k) (kn : k < n) :
      ∃ x, loop r w a i k ∈ fixesNegative b x ∧ loop r w a j n ∈ fixesNegative b x := by
    obtain ⟨u,v,y,h⟩ : ∃ u v y, n = u+v+y+i ∧ j = i+y ∧ k = i+y+v :=
      ⟨n-k,k-j,j-i,by omega⟩
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact end_pair τ a b test (by omega) (by omega) (by omega) hi
  intro a i j k l hi ij jk kl ln
  let t := n-l
  have ht : l+t = n := by omega
  have h := edge (a * (rotation n ^ t)⁻¹) (i+t) (j+t) (k+t) (by omega)
    (by omega) (by omega) (by omega)
  rw [shift_loop r w a _ _ _ (by omega) (by omega),
    show loop r w (a * (rotation n ^ t)⁻¹) (j+t) n = loop r w a j l by
      simpa only [ht] using shift_loop r w a j l t (by omega) (by omega)] at h
  exact h
theorem pairs_iff {A : Rep.{0} ℂ (Colored r w)} (b : cocycles₁ A) :
    AllSlices τ r b ↔ Pairs b := by
  refine ⟨pairs τ b,?_⟩
  intro h m l j k p q d e hm hl hj hk o
  obtain ⟨a,x,y,z,hx,xy,yz,zn,h₀,h₁⟩ := positions (r := r) τ p q d e hm hl hj hk o
  rw [Four.along_iff,h₀,h₁]
  exact h a x y z n hx xy yz zn le_rfl

end CatLib.Frobenius.Disk.Cuts
