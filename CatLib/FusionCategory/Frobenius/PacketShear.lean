/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:31:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketTightOrbit

/-! # A nontrivial shear in the two remaining dimensions -/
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


section
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) {a b : G} {y u : V}

theorem shear_powers (step : ρ a y = y + u) (fix : ρ a u = u) (k : ℕ) :
    ρ (a ^ k) y = y + k • u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',map_mul,End.mul_apply,ih,map_add,map_nsmul,fix,step,succ_nsmul]
    abel

theorem shear_infinite (step : ρ a y = y + u) (fix : ρ a u = u) (ne : u ≠ 0)
    (k : ℕ) (hk : 0 < k) : ρ (a ^ k) y ≠ y := by
  rw [shear_powers ρ step fix k]
  intro h
  have eq := add_left_cancel (h.trans (add_zero _).symm)
  rw [← Nat.cast_smul_eq_nsmul ℂ] at eq
  exact ne ((smul_eq_zero.mp eq).resolve_left (by exact_mod_cast hk.ne'))

/-- If the differences of both generators lie in one line, their
commutator fixes the line. Motion of one generator on the fixed space
of the other then gives an explicit shear. -/
theorem line_shear {H I : Submodule ℂ V} [FiniteDimensional ℂ V]
    (small : finrank ℂ I ≤ 1) (incl : I ≤ H)
    (left : ∀ v ∈ H, ρ a v - v ∈ I) (right : ∀ v ∈ H, ρ b v - v ∈ I)
    (first : ∃ v ∈ H, ρ b v = v ∧ ρ a v ≠ v)
    (second : ∃ v ∈ H, ρ a v = v ∧ ρ b v ≠ v)
    (per : ρ (a^r) = 1) (pos : 0 < r) :
    ∃ w ∈ H, ∃ d ∈ I, d ≠ 0 ∧
      ρ (a*b*(b*a)⁻¹) w = w+d ∧ ρ (a*b*(b*a)⁻¹) d = d := by
  obtain ⟨v,hv,va,vb⟩ := second
  let e := ρ b v - v
  have nz : e ≠ 0 := sub_ne_zero.mpr vb
  have mem : e ∈ I := right v hv
  have dim : finrank ℂ I = 1 := le_antisymm small (Submodule.one_le_finrank_iff.mpr
    (fun h => nz ((Submodule.mem_bot ℂ).mp (h ▸ mem))))
  have line (x : V) (hx : x ∈ I) (ne : x ≠ 0) (z : V) (hz : z ∈ I) : ∃ c : ℂ, c • x = z := by
    obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one dim
      (show (⟨x,hx⟩ : I) ≠ 0 from fun h => ne (congrArg Subtype.val h)) (⟨z,hz⟩ : I)
    exact ⟨c,congrArg Subtype.val hc⟩
  have moved : ρ a e ≠ e := by
    intro same
    obtain ⟨z,hz,_,ma⟩ := first
    obtain ⟨c,hc⟩ := line e mem nz _ (left z hz)
    have fix : ρ a (ρ a z - z) = ρ a z - z := by rw [← hc,map_smul,same]
    exact shear_infinite ρ (y := z) (by abel) fix (sub_ne_zero.mpr ma) r pos (by rw [per]; rfl)
  have ae : ρ a e ∈ I := by simpa using I.add_mem (left _ (incl mem)) mem
  have be : ρ b e ∈ I := by simpa using I.add_mem (right _ (incl mem)) mem
  obtain ⟨α,hα⟩ := line e mem nz _ ae
  obtain ⟨β,hβ⟩ := line e mem nz _ be
  have comm : ρ (a*b) e = ρ (b*a) e := by
    rw [map_mul,map_mul,End.mul_apply,End.mul_apply,← hβ,← hα,map_smul,map_smul,
      ← hα,← hβ,smul_comm]
  have ne : ρ (b*a) e ≠ 0 := fun h => nz (by
    rw [← ρ.inv_self_apply (b*a) e,h,map_zero])
  have im : ρ (b*a) e ∈ I := by
    rw [map_mul,End.mul_apply,← hα,map_smul]
    exact I.smul_mem _ be
  have act (x : V) : ρ (a*b*(b*a)⁻¹) (ρ (b*a) x) = ρ (a*b) x := by
    rw [map_mul,End.mul_apply,Representation.inv_self_apply]
  have d := left e (incl mem)
  obtain ⟨t,ht⟩ := line _ im ne _ d
  refine ⟨ρ (b*a) v,?_,_,d,sub_ne_zero.mpr moved,?_,?_⟩
  · rw [map_mul,End.mul_apply,va]
    simpa [e] using H.add_mem (incl mem) hv
  · rw [act,map_mul,map_mul,End.mul_apply,End.mul_apply,va]
    unfold e
    rw [map_sub,va]
    abel
  rw [← ht,map_smul,act,comm]
end

end CatLib.Frobenius.External.Chord.PacketTest
