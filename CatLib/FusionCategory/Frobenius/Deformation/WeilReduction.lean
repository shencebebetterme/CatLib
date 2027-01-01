/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 11:28:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.SeparatedCuts

/-! # Finite arithmetic reductions of the Weil matrices
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module IsLocalRing Filter Topology
variable {R K V I D : Type} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup V] [Module K V] [Fintype I] [DecidableEq I]
    [Fintype D] [DecidableEq D] {G : Type} [Group G] [TopologicalSpace G]
    [IsLocalRing R] {L : MRep G D R} {ρ : Representation K G V}

open External.Companion
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H] {d : H →* ProInt} {a : H} {j : G →* H}
    {O : Subalgebra R K} {T : (End K V)ˣ}
local notation "Fr" => External.Companion.frobenius

omit [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [TotallyDisconnectedSpace H] in
theorem Transports.powers (m : j.range.Normal) (i : Injective j)
    (u : Transports j ρ a T) :
    ∃ w : ℕ → G → G, ∀ n : ℕ, ActsAt w ρ n (T^n) := by
  choose w e using fun (n : ℕ) (x : G) => m.conj_mem (j x) (show j x ∈ j.range from
    ⟨x,rfl⟩) (a^n)
  exact ⟨w,fun n x => u.pow m i n x _ (e n x)⟩

theorem WeilMatrices.finite_lift (B : WeilMatrices I O ρ T.val)
    (emb : IsClosedEmbedding j) (eq : d.ker = j.range) (c : Continuous d) (e : d a = Fr)
    (u : Transports j ρ a T) (n : ℕ) :
    ∃ F : MRep H I (O ⧸ cutIdeal O n), (∀ x, ∀ᶠ y in 𝓝 x, F y = F x) ∧
      F a = (cutMap O n).mapMatrix B.turn ∧
      ∀ g, F (j g) = (cutMap O n).mapMatrix (B.geo g) := by
  let r : Matrix I I O →+* Matrix I I (O ⧸ cutIdeal O n) := (cutMap O n).mapMatrix
  have t : IsUnit B.turn := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [B.normalized];exact isUnit_one)
  apply extend_closed_periodic (L := r.toMonoidHom.comp B.geo) emb eq c e (B.locally n)
    (t.map r) (B.powers n)
  intro x y h
  change r B.turn * r (B.geo x) = r (B.geo y) * r B.turn
  rw [← map_mul,← map_mul]
  apply congrArg r
  apply (show Injective (O.val.toRingHom.mapMatrix : Matrix I I O →+* Matrix I I K)
    from Matrix.map_injective (f := O.val.toRingHom) Subtype.val_injective)
  rw [map_mul,map_mul,B.geometric,B.geometric,B.lift,← map_mul,← map_mul,u x y h]

theorem WeilMatrices.trivial (B : WeilMatrices I O ρ T.val) {g : G} (h : ρ g = 1) :
    B.geo g = 1 := by
  apply (show Injective (O.val.toRingHom.mapMatrix : Matrix I I O →+* Matrix I I K)
    from Matrix.map_injective (f := O.val.toRingHom) Subtype.val_injective)
  rw [B.geometric,h,map_one,map_one]

end CatLib.Frobenius.Deformation
