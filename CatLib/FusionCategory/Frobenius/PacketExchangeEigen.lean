/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:45:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketExchangeWord

/-! # The two exchanged eigenspaces must differ -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {l p q c : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect



variable {B} [FiniteDimensional ℂ B] {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x) (six : 6 ≤ S.card) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ i : S, p ≤ i) (last : ∀ i : S, i ≤ l)
local notation "L" => exchangeWord n r l p q c
local notation "R" => reverseWord n r l p q c

include w six pq qc first last in
theorem exchange_separates (a : ℂ)
    (le : crossingValues B l p q c ≤ End.eigenspace (B.ρ L) a) :
    ¬ End.eigenspace (B.ρ L) a ≤ End.eigenspace (B.ρ R) a := by
  intro sub
  have top : End.eigenspace (B.ρ L) a = ⊤ := by
    apply fills_shared w pq qc first last _ le
    intro i v hv
    by_cases off : i = p ∨ i = q
    · have eq := difference b (D i) v 0
      rw [inactive w pq i off,inactive w pq i off,sub_zero] at eq
      rwa [← eq]
    apply End.mem_eigenspace_iff.mpr
    rw [← End.mul_apply,exchange_intertwines w six pq qc first last i (not_or.mp off).1
      (not_or.mp off).2,End.mul_apply,End.mem_eigenspace_iff.mp (sub hv),map_smul]
  have left (v : B) : B.ρ L v = a • v :=
    End.mem_eigenspace_iff.mp (by rw [top]; trivial)
  have right (v : B) : B.ρ R v = a • v :=
    End.mem_eigenspace_iff.mp (sub (by rw [top]; trivial))
  have lp : CyclicGap l p := .inr ⟨(pq.lt.trans qc.lt).trans_le (last c),fun i => ⟨first i,last i⟩⟩
  have tail (v : B) (hv : v ∈ fixed B p q) : B.ρ (T c l) v = v :=
    hv c l (pq.lt.trans qc.lt).ne' lp.ne qc.lt.ne' (qc.lt.trans_le (last c)).ne'
  let := Defect.finite B w.ok w.size w.level w.irr
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr (missed w)
  have bound := product_bound w.ok w.size w.level w.irr pq qc first last
  have ne : productFixed B l p q c ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  obtain ⟨z,hz,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have fixedZ : B.ρ (T l q * T p c) z = z := sub_eq_zero.mp hz.2
  have same : z = a • z := by
    have e := right z
    rw [reverseWord,both_swap n r q l,map_mul,End.mul_apply,fixedZ] at e
    exact (B.ρ.inv_self_apply (T c l) z).symm.trans (by rw [tail z hz.1]; exact e)
  have one : a = 1 := sub_eq_zero.mp ((smul_eq_zero.mp
    (show (a-1) • z = 0 by rw [sub_smul,one_smul,← same,sub_self])).resolve_right nz)
  obtain ⟨v,hv,fix,move⟩ := opposite_move w six
    (show Four l p q c from .inl ⟨lp,.inl pq,.inl qc⟩)
  have eq := left v
  rw [exchangeWord,map_mul,map_mul,End.mul_apply,End.mul_apply,fix,one,one_smul] at eq
  apply move
  rw [← B.ρ.self_inv_apply (T c l) (B.ρ (T p c) v),eq,tail v hv]

end CatLib.Frobenius.External.Chord.PacketTest
