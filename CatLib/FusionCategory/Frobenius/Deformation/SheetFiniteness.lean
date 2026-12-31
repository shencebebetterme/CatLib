/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:16:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.InducedSystems

/-! # Transporting fixed-system finiteness through the chart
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

omit [TopologicalSpace G] in
theorem Intertwines.iterate (h : Intertwines (L.comp σ) L U) (k : ℕ) :
    Intertwines (L.comp (power σ k)) L (U ^ k) := by
  refine ⟨h.unit.pow k,fun g => ?_⟩
  induction k with
  | zero => rw [pow_zero,one_mul,mul_one]; rfl
  | succ n ih =>
    rw [pow_succ',mul_assoc,ih,← mul_assoc,MonoidHom.comp_apply,h.commutes,mul_assoc]
    rfl

section
variable [Fintype J.Sheets]

omit [IsTopologicalGroup F] in
theorem induced_transport (a : J.Returns α σ) (h : Intertwines (L.comp σ) L U) :
    ∃ M, Intertwines ((induce J L).comp α) (induce J L) M := by
  obtain ⟨v,k,_,t⟩ := a.steps
  let M (i : J.Sheets) := L (k i) * L v * U
  refine ⟨permute id M,permute_unit M (fun i =>
    (((Group.isUnit _).map L).mul ((Group.isUnit _).map L)).mul h.unit),fun g => ?_⟩
  have e (i : J.Sheets) : M i * L (J.step g i) =
      L (J.step (α g) i) * M (g⁻¹ • i) := by
    have w : J.step (α g) i * k (g⁻¹ • i) * v = k i * v * σ (J.step g i) := by
      rw [t]
      group
    unfold M
    rw [← mul_assoc (L (J.step (α g) i)),← mul_assoc (L (J.step (α g) i)),← map_mul,
      ← map_mul,← map_mul,w,map_mul L (k i * v),mul_assoc _ U,h.commutes,← mul_assoc]
    rfl
  change permute id M * permute (fun i => g⁻¹ • i) (fun i => L (J.step g i)) =
    permute (fun i => (α g)⁻¹ • i) (fun i => L (J.step (α g) i)) * permute id M
  rw [permute_mul,permute_mul]
  simp only [comp_id,id_comp,id_eq,a.same,e]

end

theorem finite_of_chart (q : J.GoodPrime p) (h : J.Compatible α σ) (s : Surjective α)
    (a : ∀ n : ℕ, 0 < n → FixedFinite ℓ p (power α n)) : FixedFinite ℓ p σ := by
  intro R _ _ _ _ _ _ _ c D _ _ L t z U u
  let _ := Fintype.ofFinite J.Sheets
  obtain ⟨k,pos,r⟩ := h.power s
  obtain ⟨M,m⟩ := induced_transport r (u.iterate k)
  exact finite_of_induced (a k pos R c _ (induce J L) t.induced (induce_primary q z) M m)

end CatLib.Frobenius.Deformation
