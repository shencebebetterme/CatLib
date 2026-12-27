/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:47:23 +08:00
-/
module

public import CatLib.Models.SlTwo.Spherical
public import CatLib.Models.SlTwo.PropertyF
public import CatLib.FusionCategory.Braid.TwoChannels
public import CatLib.TensorCategory.Pivotal.PairingNorm
public import CatLib.TensorCategory.Pivotal.PivotalGlobalDimension
public import CatLib.FusionCategory.Center.PivotalDimensionSquare

/-!
# Property F for the sl₂ fusion table

The proof works for every complex braided realization. Spherical descent
provides the dimension character, and naturality forces the bracket form
on the two channels of the fundamental square. The first missing vertex
determines the order of the parameter. At nonexceptional levels this makes
the braid image infinite on three or four strands (quantum-topology R268).
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open CategoryTheory MonoidalCategory FusionCenter ArtinBraid ArtinBraid.Kauffman
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k : ℕ} {C : Type*} [Category* C] [FusionCategory ℂ C]
  (e : Weight k ≃ SimpleClass C) (ht : categoryTable ℂ e = table k)

include ht

/-- The fundamental square has two channels above level one. -/
theorem fundamental_square_rank (hk : 2 ≤ k) :
    let X := (e ⟨1,by omega⟩).rep
    Module.finrank ℂ (X ⊗ X ⟶ X ⊗ X) = 2 := by
  let := SimpleClass.fintype ℂ C
  let x : Weight k := ⟨1,by omega⟩
  let T := (e x).rep ⊗ (e x).rep
  have m := hom_finrank_map_eq_sum_simples ℂ (𝟭 C) T T
  dsimp only [Functor.id_obj] at m
  change Module.finrank ℂ (T ⟶ T) = 2
  rw [m,← e.sum_comp]
  have h (j : Weight k) : Module.finrank ℂ ((e j).rep ⟶ T) = table k x x j := by
    rw [← ht]
    rfl
  simp_rw [← simple_hom_finrank_swap ℂ (e _).rep,h]
  have step := fundamental_sum (table k x x) (by omega) 0 (by omega)
  simp only [Nat.cast_id] at step
  rw [step]
  simp [wallValue,hk,x,table,fusion,fusionCoeff,Nat.even_iff]
  split_ifs <;> omega

private theorem fundamental_dimensions (p : PivotalStructure C) (hk : 2 ≤ k) :
    let x : Weight k := ⟨1,by omega⟩
    let d := fun i => pivotalDimension ℂ p (e i).rep
    d x ^ 2 ≠ 1 ∧ ∀ q : ℂ, q ≠ 0 → d x = q + q⁻¹ → IsPrimitiveRoot (q ^ 2) (k+2) := by
  let := SimpleClass.fintype ℂ C
  let x : Weight k := ⟨1,by omega⟩
  let d := fun i => pivotalDimension ℂ p (e i).rep
  have h₀ : d 0 = 1 := by
    unfold d
    rw [vacuum_label e ht]
    exact (congrArg (TensorCategory.unitEndEquiv (C := C) (k := ℂ)).symm
      (pivotalDimension_iso p (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit p)
  have hn (i) : d i ≠ 0 := simple_quantumDimension_ne_zero ℂ (X := (e i).rep) (p.iso.app (e i).rep)
  have mul (i) : d x * d i = ∑ j, (table k x i j : ℂ) * d j := by
    unfold d
    rw [← ht,← pivotalDimension_tensor,pivotalDimension_sum_simples,← e.sum_comp]
    rfl
  refine ⟨?_, fun _ hq h₁ => order_of_fundamental (by omega) d h₀ hn mul hq h₁⟩
  have m := (mul x).trans (fundamental_sum d (by omega) 0 (by omega))
  have d₂ : d ⟨2,by omega⟩ ≠ 0 := hn _
  have h : d x ^ 2 = 1 + d ⟨2,by omega⟩ := by
    rw [sq,m,← h₀]
    simp [wallValue,hk]
  rw [h]
  exact fun e => d₂ (add_left_cancel (e.trans (add_zero _).symm))

variable [BraidedCategory C]

/-- The order of the fourth power of the bracket parameter is forced
by the level. No normalization of the choice of self-duality is needed. -/
theorem fundamental_bracket (hk : 2 ≤ k) {X : C} (u : X ≅ (e ⟨1,by omega⟩).rep)
    [a : ExactPairing X X] :
    ∃ A : ℂ, IsPrimitiveRoot (A ^ 4) (k+2) ∧
      η_ X X ≫ ε_ X X = (-(A ^ 2) - A⁻¹ ^ 2) • 𝟙 (𝟙_ C) ∧
      (β_ X X).hom = A • 𝟙 (X ⊗ X) + A⁻¹ • (ε_ X X ≫ η_ X X) := by
  let x : Weight k := ⟨1,by omega⟩
  let : Simple X := Simple.of_iso u
  obtain ⟨p,hs⟩ := spherical_of_table e ht
  let d := pivotalDimension ℂ p (e x).rep
  let δ := pairingTrace ℂ a a
  have loop : η_ X X ≫ ε_ X X = δ • 𝟙 (𝟙_ C) :=
    (pairingTrace_eq_iff ℂ a a δ).mp rfl
  have eq : d ^ 2 = δ ^ 2 := by
    have iso : pivotalDimension ℂ p X = d :=
      congrArg (TensorCategory.unitEndEquiv (C := C) (k := ℂ)).symm (pivotalDimension_iso p u)
    have dual : pivotalDimension ℂ p (Xᘁ : C) = pivotalDimension ℂ p X :=
      congrArg (TensorCategory.unitEndEquiv (C := C) (k := ℂ)).symm (hs X).symm
    rw [sq,sq,← iso]
    change _ = pairingNorm ℂ a a
    rw [pairingNorm_eq ℂ a a (p.iso.app X),squaredNorm_pivotal,dual]
  obtain ⟨hne,root⟩ := fundamental_dimensions e ht p hk
  have rank := (Linear.homCongr ℂ (u ⊗ᵢ u) (u ⊗ᵢ u)).finrank_eq.trans
    (fundamental_square_rank e ht hk)
  obtain ⟨A,hA,hδ,hβ⟩ := exists_bracket loop (id_nonzero X) (fun h => hne (eq.trans h)) rank
  refine ⟨A,?_,hδ ▸ loop,hβ⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with same|opp
  · have h := root (-(A ^ 2)) (neg_ne_zero.mpr (pow_ne_zero _ hA)) (by
      change d = _
      rw [same,hδ,inv_neg,inv_pow]
      ring)
    rwa [neg_sq,← pow_mul] at h
  · have h := root (A ^ 2) (pow_ne_zero _ hA) (by
      change d = _
      rw [opp,hδ,inv_pow]
      ring)
    rwa [← pow_mul] at h

/-- On a nonexceptional level, three strands suffice unless the level
is eight. In that case four suffice. -/
theorem infinite_fundamental_image (hk : 3 ≤ k) (hne : k ≠ 4) {X : C}
    (u : X ≅ (e ⟨1,by omega⟩).rep) :
    ¬ (Set.range (rep X (if k = 8 then 4 else 3))).Finite := by
  let i : Weight k := ⟨1,by omega⟩
  let dual := u ≪≫ (selfDual_of_table e ht (e i)).some ≪≫ dualIso u
  let := exactPairingCongrRight (X := X) dual
  let : Simple X := Simple.of_iso u
  obtain ⟨A,ha,loop,br⟩ := fundamental_bracket e ht (by omega) u
  by_cases he : k = 8
  · rw [ite_eq_left he]
    rw [show k+2 = 10 by omega] at ha
    exact fun h => not_finite_range_homRep_four ha loop br (id_nonzero X)
      (homRep_finite_of_rep ℂ _ X _ h)
  · rw [ite_eq_right he]
    exact fun h => not_finite_range_homRep (by omega) (by omega) (by omega)
      ha loop br (id_nonzero X) (homRep_finite_of_rep ℂ X X _ h)

/-- The finite-image criterion for complex braided realizations of the sl₂
fusion rules. The generator may be any representative of weight one. At
levels zero and one every object works. The last condition only tests a
single tensor power. -/
theorem propertyF_tfae (X : C)
    (weight : ∀ hk : 2 ≤ k, Nonempty (X ≅ (e ⟨1,by omega⟩).rep)) :
    List.TFAE [
      ∀ n, (Set.range (rep X n)).Finite,
      PropertyF C,
      ∀ (Y : C) (n : ℕ) (a : C), Simple a → (Set.range (homRep ℂ a Y n)).Finite,
      ∀ (Y : C) (n : ℕ) (a : C), Simple a →
        (Set.range fun b : GroupOn n => fun f : tensorPower Y n ⟶ a =>
          (rep Y n b).asIso.hom ≫ f).Finite,
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 4,
      IsWeaklyIntegralFusion (C := C) ℂ,
      (Set.range (rep X (if k = 8 then 4 else 3))).Finite] := by
  tfae_have 2 → 1 := fun h n => h X n
  tfae_have 2 ↔ 3 := propertyF_iff_homRep ℂ
  tfae_have 2 ↔ 4 := propertyF_iff_into ℂ
  tfae_have 6 ↔ 5 := weaklyIntegral_iff ℂ e ht
  tfae_have 6 → 2 := propertyF_of_weaklyIntegral ℂ e ht
  tfae_have 1 → 7 := fun h => h _
  tfae_have 7 → 5 := by
    intro h
    by_contra ne
    obtain ⟨u⟩ := weight (by omega)
    exact infinite_fundamental_image e ht (by omega) (by omega) u h
  tfae_finish

/-- Property F is equivalent to weak integrality at every level. -/
theorem propertyF_iff_weaklyIntegral :
    PropertyF C ↔ IsWeaklyIntegralFusion (C := C) ℂ := by
  let X := (e ⟨min 1 k,by omega⟩).rep
  have wt (hk : 2 ≤ k) : Nonempty (X ≅ (e ⟨1,by omega⟩).rep) := by
    unfold X
    rw [show (⟨min 1 k,by omega⟩ : Weight k) = ⟨1,by omega⟩ by exact Fin.ext (min_eq_left (by omega))]
    exact ⟨Iso.refl _⟩
  exact (propertyF_tfae e ht X wt).out 2 6

end CatLib.SlTwo
