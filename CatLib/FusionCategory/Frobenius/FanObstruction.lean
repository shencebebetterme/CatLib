/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 07:32:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SparseFan
public import CatLib.FusionCategory.Frobenius.ThinNeighbors

/-! # Two short twists at one mark cannot both attain the rank bound

Enlarge each kernel by its far endpoint primitive. At equality, both
enlargements coincide by the fan count. Every twist ending in the
opposite packet preserves one of them and hence preserves both.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n r : ℕ} {S : Finset ℕ}
    {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "T" => bothEnds (S := S) n r
local notation "F" => delta (homogeneous β)
local notation "v" => (fun i => (x i,(1 : ℂ)))

section
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) {g h : G} {z : V}

theorem preserves_enlargement (c : Commute g h) (fix : ρ g z = z)
    (L : Submodule ℂ V) (eq : L = LinearMap.ker (ρ h - 1) ⊔ Submodule.span ℂ {z}) :
    g ∈ preservesKernel ρ L.mkQ := by
  have keep (y : G) (comm : Commute y h) (m : ρ y z = z) (u : V) (hu : u ∈ L) : ρ y u ∈ L := by
    rw [eq] at hu ⊢
    obtain ⟨w,hw,t,ht,rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp ht
    rw [map_add,map_smul,m]
    exact Submodule.add_mem_sup ((kernel_commute ρ comm w).mpr hw)
      (Submodule.mem_span_singleton.mpr ⟨a,rfl⟩)
  intro u
  change Submodule.Quotient.mk (ρ g u) = (0 : V ⧸ L) ↔ Submodule.Quotient.mk u = (0 : V ⧸ L)
  rw [Submodule.Quotient.mk_eq_zero,Submodule.Quotient.mk_eq_zero]
  refine ⟨fun t => ?_,keep _ c fix u⟩
  have inv : ρ g⁻¹ z = z := by
    have e := congrArg (ρ g⁻¹) fix
    rwa [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply,eq_comm] at e
  have e := keep _ c.inv_left inv _ t
  rwa [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply] at e

end

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

theorem enlargements (size : 6 ≤ S.card) {a c e : S}
    (left : finrank ℂ (LinearMap.ker (F c a)) + 7 ≤ 2*S.card)
    (right : finrank ℂ (LinearMap.ker (F c e)) + 7 ≤ 2*S.card)
    (hit : F c a (v a) ≠ 0) (hit' : F c e (v e) ≠ 0) :
    ∃ L : Submodule ℂ (B × ℂ),
      L = LinearMap.ker (F c a) ⊔ Submodule.span ℂ {v a} ∧
      L = LinearMap.ker (F c e) ⊔ Submodule.span ℂ {v e} ∧
      finrank ℂ L + 6 = 2*S.card := by
  let U (i : S) := LinearMap.ker (F c i) ⊔ Submodule.span ℂ {v i}
  let L := U a ⊓ U e
  have mem (j i : S) (ne : i ≠ c) : v i ∈ U j := by
    by_cases m : i = j
    · subst i
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    exact Submodule.mem_sup_left (w.support _ _ _ ne m)
  have single (i : S) (ne : i ≠ c) : v i ∈ L := ⟨mem a i ne,mem e i ne⟩
  have large := w.fan_count size c L single (fun u fix =>
    ⟨Submodule.mem_sup_left (fix a),Submodule.mem_sup_left (fix e)⟩)
  have bound (i : S) (h : finrank ℂ (LinearMap.ker (F c i)) + 7 ≤ 2*S.card)
      (hit : F c i (v i) ≠ 0) : finrank ℂ (U i) + 6 ≤ 2*S.card := by
    unfold U
    rw [Submodule.finrank_sup_span_singleton (show v i ∉ LinearMap.ker (F c i) from hit)]
    omega
  have ha := bound a left hit
  have he := bound e right hit'
  have la : L = U a := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  have le : L = U e := Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
  rw [← la] at ha
  exact ⟨L,la,le,by omega⟩

theorem opposite_top
    {a b c d e p q : S} (ab : Gap a b) (bc : Gap b c) (cd : Gap c d) (de : Gap d e)
    (gap : CyclicGap p q)
    (out : ∀ k, k = p ∨ k = q → k ≠ a ∧ k ≠ b ∧ k ≠ d ∧ k ≠ e)
    {L : Submodule ℂ (B × ℂ)}
    (la : L = LinearMap.ker (F c a) ⊔ Submodule.span ℂ {v a})
    (le : L = LinearMap.ker (F c e) ⊔ Submodule.span ℂ {v e}) : L = ⊤ := by
  have keep (i k : S) (hk : k = p ∨ k = q) :
      T i k ∈ preservesKernel (homogeneous β) L.mkQ := by
    have t := out k hk
    by_cases h : i = a ∨ i = b
    · apply preserves_enlargement _ _ _ _ le
      · apply commute_of_separated w.ok
        exact CyclicGap.sep (.inl cd) (.inl de)
          (by have := ab.lt; have := bc.lt; have := cd.lt; grind) t.2.2.1
      exact sub_eq_zero.mp (w.support i k e
        (by have := ab.lt; have := bc.lt; have := cd.lt; have := de.lt; grind) t.2.2.2.symm)
    apply preserves_enlargement _ _ _ _ la
    · rw [both_swap n r c a]
      apply commute_of_separated w.ok
      exact CyclicGap.sep (.inl ab) (.inl bc) (by grind) t.2.1
    exact sub_eq_zero.mp (w.support i k a (by grind) t.1.symm)
  apply top_unique
  intro u _
  exact (Submodule.Quotient.mk_eq_zero _).mp (w.packet_span gap L.mkQ b
    ((Submodule.Quotient.mk_eq_zero _).mpr (by rw [la]; exact Submodule.mem_sup_left (w.support c a b bc.lt.ne ab.lt.ne.symm)))
    (fun i => (preservesKernel _ _).mul_mem (keep i p (.inl rfl))
      ((preservesKernel _ _).inv_mem (keep i q (.inr rfl)))) u)

theorem opposite_packet (size : 6 ≤ S.card)
    {a b c d e p q : S} (ab : Gap a b) (bc : Gap b c) (cd : Gap c d) (de : Gap d e)
    (gap : CyclicGap p q)
    (out : ∀ k, k = p ∨ k = q → k ≠ a ∧ k ≠ b ∧ k ≠ d ∧ k ≠ e)
    (left : finrank ℂ (LinearMap.ker (F c a)) + 7 ≤ 2*S.card)
    (right : finrank ℂ (LinearMap.ker (F c e)) + 7 ≤ 2*S.card)
    (dim : 2*S.card ≤ finrank ℂ B + 6) : False := by
  obtain ⟨L,la,le,ha⟩ := w.enlargements size left right
    (by rw [w.rules.symm]; exact (w.short ab bc).1) (w.short cd de).2
  have top := w.opposite_top ab bc cd de gap out la le
  rw [top,finrank_top,finrank_prod,finrank_self] at ha
  omega

end WindowWitness
end CatLib.Frobenius.External.Chord
