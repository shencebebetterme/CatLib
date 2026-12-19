/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:41:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketEscape

/-! # Both crossing twists must mix nontrivial eigenspaces outside the tail -/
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
variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The image line lies in a nontrivial eigenspace, and the other
twist takes some vector of this eigenspace out of it. -/
def Mixes (A C : End ℂ V) (H I : Submodule ℂ V) : Prop :=
  ∃ a : ℂ, a ≠ 1 ∧ I ≤ A.eigenspace a ∧
    ∃ v ∈ A.eigenspace a, v ∉ H ∧ C v ∉ A.eigenspace a

theorem Mixes.repeated {A C : End ℂ V} {H I : Submodule ℂ V}
    [FiniteDimensional ℂ V] (mix : Mixes A C H I) (le : I ≤ H) (dim : finrank ℂ I = 1) :
    ∃ a : ℂ, a ≠ 1 ∧ 2 ≤ finrank ℂ (A.eigenspace a) := by
  obtain ⟨a,ne,sub,v,hv,out,_⟩ := mix
  have lt : I < A.eigenspace a := lt_iff_le_not_ge.mpr ⟨sub,fun back => out (le (back hv))⟩
  have := Submodule.finrank_lt_finrank_of_lt lt
  exact ⟨a,ne,by omega⟩
end

variable {B} [FiniteDimensional ℂ B]

theorem eigen_escape {i j a d : S} {H I : Submodule ℂ B}
    (escape : Escape B i j H) (small : finrank ℂ I ≤ 1) (incl : I ≤ H)
    (left : ∀ v ∈ H, B.ρ (T a d) v - v ∈ I) (right : H.map (changeMap B i j) ≤ I)
    (move : ∃ v ∈ H, B.ρ (T a d) v ≠ v)
    (fix : ∃ u : B, B.ρ (T a d) u = u ∧ B.ρ (T i j) u ≠ u)
    (comm : ∀ k t : S, k ≠ i → t ≠ i → Commute (T k t) (T a d))
    (ok : S ⊆ Finset.Icc 1 n) (hr : 0 < r) :
    Mixes (B.ρ (T a d)) (B.ρ (T i j)) H I := by
  obtain ⟨v,hv,ne⟩ := move
  let e := B.ρ (T a d) v - v
  have nz : e ≠ 0 := sub_ne_zero.mpr ne
  have mem : e ∈ I := left v hv
  have dim : finrank ℂ I = 1 := le_antisymm small (Submodule.one_le_finrank_iff.mpr
    (fun h => nz ((Submodule.mem_bot ℂ).mp (h ▸ mem))))
  have line (z : B) (hz : z ∈ I) : ∃ c : ℂ, c • e = z := by
    obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one dim
      (show (⟨e,mem⟩ : I) ≠ 0 from fun h => nz (congrArg Subtype.val h)) (⟨z,hz⟩ : I)
    exact ⟨c,congrArg Subtype.val hc⟩
  obtain ⟨α,hα⟩ := line _ (show B.ρ (T a d) e ∈ I by
    simpa using I.add_mem (left e (incl mem)) mem)
  have diff : α ≠ 1 := by
    rintro rfl
    rw [one_smul] at hα
    exact shear_infinite B.ρ (y := v) (by unfold e; abel) hα.symm nz r hr
      (by rw [both_period ok,map_one]; rfl)
  let E := End.eigenspace (B.ρ (T a d)) α
  have sub : I ≤ E := by
    intro z hz
    obtain ⟨t,rfl⟩ := line z hz
    exact E.smul_mem t (End.mem_eigenspace_iff.mpr hα.symm)
  have proper : E ≠ ⊤ := by
    obtain ⟨u,hu,hit⟩ := fix
    intro top
    have hu' := End.mem_eigenspace_iff.mp (show u ∈ E by rw [top]; trivial)
    have z : (α - 1) • u = 0 := by rw [sub_smul,one_smul,← hu',hu,sub_self]
    have := (smul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr diff)
    exact hit (by rw [this,map_zero])
  have stable (k t : S) (ki : k ≠ i) (ti : t ≠ i) (z : B) (hz : z ∈ E) :
      B.ρ (T k t) z ∈ E := by
    apply End.mem_eigenspace_iff.mpr
    rw [← End.mul_apply,((comm k t ki ti).map B.ρ).symm.eq,End.mul_apply,
      End.mem_eigenspace_iff.mp hz,map_smul]
  obtain ⟨z,hz,out⟩ := escape E proper (right.trans sub) stable
  refine ⟨α,diff,sub,z,hz,fun h => out ?_,out⟩
  have ch : B.ρ (T i j) z - z ∈ E := sub (right ⟨z,h,rfl⟩)
  simpa using E.add_mem ch hz

end CatLib.Frobenius.External.Chord.PacketTest
