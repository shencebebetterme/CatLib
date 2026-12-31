/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:15:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.BlockMatrices
public import CatLib.FusionCategory.Frobenius.Deformation.FixedSystems

/-! # Inducing adic representations along a pencil
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open IsLocalRing External.Companion External.Companion.Weights Filter Topology
open Pencil
variable {I D R S F G : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [CommRing R] [CommRing S] [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [Group G] [TopologicalSpace G] {x : F} {J : Chart x G}
    {L : MRep G D R} {U : Matrix D D R} {α : F →* F} {σ : G →* G} {p ℓ : ℕ}

omit [IsTopologicalGroup F] in
def induce (J : Chart x G) [Fintype J.Sheets] (L : MRep G D R) :
    MRep F (J.Sheets × D) R where
  toFun g := permute (fun i : J.Sheets => g⁻¹ • i) (fun i => L (J.step g i))
  map_one' := by
    simp only [inv_one,one_smul,Chart.step_one,map_one]
    exact permute_one
  map_mul' g h := by
    rw [permute_mul]
    simp only [Chart.step_mul,map_mul,mul_inv_rev,mul_smul]
    rfl

variable [Fintype J.Sheets]

omit [IsTopologicalGroup F] in
theorem induce_scalar (f : R →+* S) :
    scalar f (induce J L) = induce J (scalar f L) :=
  MonoidHom.ext fun g => map_permute f (fun i : J.Sheets => g⁻¹ • i) (fun i => L (J.step g i))

theorem Adic.induced [IsLocalRing R] (a : Adic L) : Adic (induce J L) := by
  have : DiscreteTopology J.Sheets := QuotientGroup.discreteTopology J.op
  intro n g
  have s (i : J.Sheets) : ∀ᶠ h in 𝓝 g, h⁻¹ • i = g⁻¹ • i :=
    (J.action_continuous i).continuousAt.eventually
      (show ∀ᶠ j in 𝓝 (g⁻¹ • i), j = g⁻¹ • i from (isOpen_discrete _).mem_nhds rfl)
  have u (i : J.Sheets) : ∀ᶠ h in 𝓝 g, Deformation.scalar (level R n) L (J.step h i) =
      Deformation.scalar (level R n) L (J.step g i) :=
    (J.step_continuous i).continuousAt.eventually (a n (J.step g i))
  filter_upwards [eventually_all.mpr s,eventually_all.mpr u] with h e t
  rw [induce_scalar]
  exact congrArg₂ permute (funext e) (funext t)

theorem induce_primary (q : J.GoodPrime p) (z : ∀ g, Primary p g → L g = 1)
    (g : F) (h : Primary p g) : induce J L g = 1 := by
  exact (congrArg₂ permute (funext (J.stationary q h))
    (funext (fun i => z _ (J.step_primary q h i)))).trans permute_one

omit [IsTopologicalGroup F] in
theorem induce_base (h : J.sheet) (i j : D) :
    induce J L h.val (J.base,i) (J.base,j) = L (J.map h) i j := by
  have u : h.val⁻¹ • J.base = J.base := by
    rw [Chart.base,Chart.smul_class,mul_one]
    exact (QuotientGroup.eq.mpr (by rw [inv_one,one_mul]; exact inv_mem h.property)).symm
  have v : J.step h.val J.base = J.map h := by
    apply congrArg J.map
    apply Subtype.ext
    change (J.rep _)⁻¹ * _ * J.rep _ = h.val
    rw [u,Chart.base_rep,inv_one,one_mul,mul_one]
  change (if J.base = h.val⁻¹ • J.base then L (J.step h.val J.base) i j else 0) = _
  rw [u,v,ite_eq_left rfl]

omit [IsTopologicalGroup F] in
theorem finite_of_induced (h : (range (induce J L)).Finite) : (range L).Finite := by
  let f (M : Matrix (J.Sheets × D) (J.Sheets × D) R) :=
    Matrix.of fun i j => M (J.base,i) (J.base,j)
  apply (h.image f).subset
  rintro _ ⟨g,rfl⟩
  obtain ⟨u,rfl⟩ := J.onto g
  exact ⟨_,mem_range_self u.val,Matrix.ext (induce_base u)⟩

end CatLib.Frobenius.Deformation
