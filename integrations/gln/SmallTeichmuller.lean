/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:14:29 +08:00
-/
import integrations.gln.TripodFrobenius
import Lean.Util.CollectAxioms

/-! # Positive powers with prescribed congruences in the Teichmüller group -/

noncomputable section
namespace CatLib.Frobenius.Gln.Tripod
open Function Set PadicSections PadicSections.GrothendieckTeichmullerTheory
open External.Companion External.Companion.Specialization External.Companion.Specialization.Mixed
open External.Companion.Specialization.Mixed.Line
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

attribute [local instance] scalarTower algebraic galois

variable {π : Map} {j : Qb →+* ℂ} {p : ℕ}
  {m : ProfiniteInt₃} {f r : F2} {t : RatFuncClosure₂}
  {σ : Qb ≃ₐ[ℚ] Qb} {α : RingAut RatFuncClosure₂}


theorem trivial_action (w : F2) : act 1 1 w = w := by
  simp only [act,GrothendieckTeichmullerTheory.lp,K.profinitePow_one,one_mul,inv_one,mul_one,K.ev_id]

theorem trivial_pair : IsGrothendieckTeichmullerPair 1 1 := by
  refine ⟨Subgroup.one_mem _,by simp,by simp [K.profinitePow_one],by simp,?_⟩
  rw [show ⇑(act 1 1) = id from funext trivial_action]
  exact bijective_id

theorem trivial_ind (π : Map) : Ind π 1 (act 1 1) := by
  refine ⟨1,fun _ => rfl,fun g g' e => ?_⟩
  rw [trivial_action,show g' = g from Subtype.ext (by simpa only [one_mul,inv_one,mul_one] using e)]

theorem continuous_pair (h : Mark j π) :
    ∃ s : Gal(Qb/ℚ) → ProfiniteInt₃ × F2, Continuous s ∧ s 1 = (1,1) ∧
      ∀ σ, IsGrothendieckTeichmullerPair (s σ).1 (s σ).2 ∧ Ind π σ (act (s σ).1 (s σ).2) := by
  obtain ⟨s,i,l,c,_⟩ := (iso j).2 π h
  have v (σ) : IsGrothendieckTeichmullerPair (s σ).1 (s σ).2 ∧ Ind π σ (act (s σ).1 (s σ).2) :=
    ⟨i.mapsTo (mem_univ _),l σ⟩
  exact ⟨s,c,((main' j).2 π h).1 1 |>.unique (v _) ⟨trivial_pair,trivial_ind π⟩,v⟩

theorem return_power {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [TotallyDisconnectedSpace A] [T2Space A] (a : A) {U : Set A}
    (o : IsOpen U) (e : 1 ∈ U) : ∃ n : ℕ, 0 < n ∧ a^n ∈ U := by
  obtain ⟨D,r⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o e
  have : D.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact ⟨_,Nat.pos_of_ne_zero this.index_ne_zero,r (D.toSubgroup.pow_index_mem a)⟩

theorem small_power (h : Mark j π) (σ : Gal(Qb/ℚ))
    {U : Set F2} (o : IsOpen U) (u : 1 ∈ U) (M : ℕ) (pos : 0 < M) :
    ∃ (n : ℕ) (m : ProfiniteInt₃) (f : F2), 0 < n ∧
      IsGrothendieckTeichmullerPair m f ∧ Ind π (σ^n) (act m f) ∧
      (∃ b : ProfiniteInt₃, m = b^M) ∧ f ∈ U := by
  obtain ⟨s,c,e,v⟩ := continuous_pair h
  obtain ⟨_,_,_,_,_,_,r,t,_,_,_,k,_⟩ := P1.p1_all.zh
  let D : Set (ProfiniteInt₃ × F2) := {a | r ⟨M,pos⟩ a.1 = 0 ∧ a.2 ∈ U}
  have openD : IsOpen D :=
    (((t _).isOpen_fiber 0).preimage continuous_fst).inter (o.preimage continuous_snd)
  have one : 1 ∈ s ⁻¹' D := by
    rw [mem_preimage,e]
    exact ⟨(k _ _).mpr ⟨1,(one_pow M).symm⟩,u⟩
  obtain ⟨n,pn,w⟩ := return_power σ (openD.preimage c) one
  exact ⟨n,_,_,pn,(v _).1,(v _).2,(k ⟨M,pos⟩ _).mp w.1,w.2⟩

theorem fixes_torsion {M : ℕ} {A : Type} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [CompactSpace A] [TotallyDisconnectedSpace A]
    (e : ∃ b, m = b^M) {x : A} (h : x^M = 1) : lp x m = x := by
  obtain ⟨b,rfl⟩ := e
  have a : zp x (b ^ M) = 1 := by
    change Hat.lift (zpowersHom _ _) (b ^ M) = 1
    rw [map_pow]
    exact K.hat_ind (S := {b | zp x b ^ M = 1})
      (isClosed_eq ((K.continuous_profinitePow x).pow M) continuous_const) (fun g => by
        rw [mem_ofPred_eq,K.profinitePow_of,← zpow_natCast,← zpow_mul,zpow_mul',zpow_natCast,h,one_zpow]) b
  rw [GrothendieckTeichmullerTheory.lp,a,one_mul,one_mul]

end CatLib.Frobenius.Gln.Tripod
