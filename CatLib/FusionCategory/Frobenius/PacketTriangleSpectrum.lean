/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:45:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketExchangeEigen

/-! # Three linked repeated eigenvalues in the one-line case -/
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



def CrossingSpectrum (l p q c : S) : Prop :=
  ∃ a b : ℂ, a ≠ 1 ∧ b ≠ 1 ∧ a*b ≠ 1 ∧
    2 ≤ finrank ℂ (End.eigenspace (B.ρ (T p c)) a) ∧
    2 ≤ finrank ℂ (End.eigenspace (B.ρ (T q l)) b) ∧
    2 ≤ finrank ℂ (End.eigenspace (B.ρ (exchangeWord n r l p q c)) (a*b))

variable {B} [FiniteDimensional ℂ B] {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x) (six : 6 ≤ S.card) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ i : S, p ≤ i) (last : ∀ i : S, i ≤ l)
local notation "L" => exchangeWord n r l p q c
local notation "R" => reverseWord n r l p q c

include w six pq qc first last in
theorem crossing_spectrum (small : finrank ℂ (fixed B p q) ≤ finrank ℂ (jointFixed B l p q c) + 2) :
    CrossingSpectrum B l p q c := by
  obtain ⟨dim,⟨α,na,e₁,v,hv,mv,_⟩,β,nb,e₂,u,hu,mu,_⟩ :=
    crossing_mixing w six pq qc first last small
  let I := imageSum B l p q c
  have le : I ≤ fixed B p q := image_sum_le B w.ok pq qc first last
  have lp : CyclicGap l p := .inr ⟨(pq.lt.trans qc.lt).trans_le (last c),fun i => ⟨first i,last i⟩⟩
  have cl : c < l := lt_of_le_of_ne (last c)
    (CyclicGap.three w.size lp (.inl pq) (.inl qc)).symm
  have act (z : B) (hz : z ∈ I) : B.ρ (T p c * T q l) z = (α*β) • z := by
    rw [map_mul,End.mul_apply,End.mem_eigenspace_iff.mp (e₂ hz),map_smul,
      End.mem_eigenspace_iff.mp (e₁ hz),smul_smul,mul_comm β]
  have nontriv : α*β ≠ 1 := by
    obtain ⟨t,ht,fix,moved⟩ := opposite_move w six
      (show Four l p q c from .inl ⟨lp,.inl pq,.inl qc⟩)
    let d := B.ρ (T p c) t - t
    have mem : d ∈ I := Submodule.mem_sup_left ⟨t,ht,rfl⟩
    intro eq
    have stable := act d mem
    rw [eq,one_smul] at stable
    have step : B.ρ (T p c * T q l) t = t+d := by
      rw [map_mul,End.mul_apply,fix]
      unfold d
      abel
    exact shear_infinite B.ρ step stable (sub_ne_zero.mpr moved) r w.level
      (by rw [product_period w.ok pq.lt qc.lt cl,map_one]; rfl)
  have tail (z : B) (hz : z ∈ I) : B.ρ (T c l)⁻¹ z = z := by
    have fix := le hz c l (pq.lt.trans qc.lt).ne' lp.ne qc.lt.ne' (qc.lt.trans cl).ne'
    have eq := B.ρ.inv_self_apply (T c l) z
    rwa [fix] at eq
  have left : I ≤ End.eigenspace (B.ρ L) (α*β) := by
    intro z hz
    apply End.mem_eigenspace_iff.mpr
    rw [exchangeWord,map_mul,End.mul_apply,act z hz,map_smul,tail z hz]
  have right : I ≤ End.eigenspace (B.ρ R) (α*β) := by
    intro z hz
    apply End.mem_eigenspace_iff.mpr
    rw [reverseWord,map_mul,map_mul,End.mul_apply,End.mul_apply,End.mem_eigenspace_iff.mp (e₁ hz),
      map_smul,End.mem_eigenspace_iff.mp (e₂ hz),smul_smul,map_smul,tail z hz]
  have sub : crossingValues B l p q c ≤ I :=
    (crossing_images B w.ok pq qc l).trans (inf_le_left.trans le_sup_left)
  have diff := exchange_separates w six pq qc first last (α*β) (sub.trans left)
  have twice (E : Submodule ℂ B) (inc : I ≤ E) (no : ¬ E ≤ I) : 2 ≤ finrank ℂ E := by
    have h := Submodule.finrank_lt_finrank_of_lt (lt_iff_le_not_ge.mpr ⟨inc,no⟩)
    change finrank ℂ I = 1 at dim
    omega
  exact ⟨α,β,na,nb,nontriv,twice _ e₁ (fun h => mv (le (h hv))),
    twice _ e₂ (fun h => mu (le (h hu))),twice _ left (fun h => diff (h.trans right))⟩

end CatLib.Frobenius.External.Chord.PacketTest
