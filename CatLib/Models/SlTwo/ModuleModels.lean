/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:41:02 +08:00
-/
module

public import CatLib.Models.SlTwo.EvenLevelAlgebra
public import CatLib.Models.SlTwo.E6Extension
public import CatLib.Models.SlTwo.E7Extension
public import CatLib.Models.SlTwo.E8Extension
public import CatLib.Models.SlTwo.InductionRecognition
public import CatLib.FusionCategory.Frobenius.DynkinIso

/-! # Models for all ADE module categories

For each rank we produce a connected separable algebra whose multiplication
is determined by its carrier up to isomorphism. For odd D and for E₇ the
algebra is allowed to be noncommutative.
-/

@[expose] public section
namespace CatLib.SlTwo.SU2
open CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u
variable {k r : ℕ}

/-- The seven-vertex model cannot carry a commutative multiplication. -/
theorem E7.not_commutative : ¬ IsCommMonObj E7.algebra.X := by
  intro comm
  have h : IsConnectedEtaleAlgebraObject ℂ E7.algebra.X := ⟨⟨comm,E7.separable⟩,E7.connected⟩
  obtain ⟨G,e,shape,_⟩ := extension_graph (by decide) E7.algebra.X
    ((standard_positive 16).twist_eq_id h) h
  exact shape.ne_seven rfl (((Nat.card_congr e).trans Nat.card_eq_fintype_card).symm.trans E7.rank)

/-- The possible numbers of simple modules in an indecomposable action at level `k`. -/
def IsModuleRank (k r : ℕ) : Prop :=
  r=k+1 ∨ (4≤k ∧ Even k ∧ r=k/2+2) ∨ (k=10 ∧ r=6) ∨ (k=16 ∧ r=7) ∨ (k=28 ∧ r=8)

theorem model_of_rank (ranks : IsModuleRank k r) :
    ∃ A : Mon (SU2 k), IsSeparableAlgebraObject A.X ∧
      Module.finrank ℂ (𝟙_ (SU2 k) ⟶ A.X) = 1 ∧
      Nat.card (SimpleClass (RightModules A.X)) = r ∧
      ∀ B : Mon (SU2 k), IsSeparableAlgebraObject B.X →
        Module.finrank ℂ (𝟙_ (SU2 k) ⟶ B.X) = 1 → Nonempty (B.X ≅ A.X) → Nonempty (B ≅ A) := by
  rcases ranks with rfl|⟨pos,even,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have u : IsConnectedEtaleAlgebraObject ℂ (𝟙_ (SU2 k)) :=
      isConnectedEtale_tensorUnit ℂ (TensorCategory.unitEndEquiv (SU2 k) ℂ).bijective
    refine ⟨Mon.trivial _,u.1.2,u.2,vacuum_rank k,?_⟩
    rintro B _ _ ⟨e⟩
    exact ⟨(vacuum_unique_of_iso B e).some.symm⟩
  · have hk : 0 < k := by omega
    have sep := EvenLevel.separable k hk even
    have dim := EvenLevel.connected k hk even
    refine ⟨EvenLevel.algebra k even,sep,dim,EvenLevel.rank k hk even,?_⟩
    rintro B sb db ⟨e⟩
    let t : EvenLevel.J k ⊗ EvenLevel.J k ≅ 𝟙_ (SU2 k) :=
      (channels k).lineTensorIsoOfUnique (k:=ℂ) (Fin.last k) (Fin.last k) 0 (EvenLevel.output k)
    exact TwoSummandAlgebra.Splitting.nonempty_iso_of_involution_of_separable ℂ
      t sb db sep dim e (Iso.refl _)
  · refine ⟨E6.algebra,E6.etale.1.2,E6.etale.2,E6.rank,?_⟩
    rintro B sb _ ⟨e⟩
    let t : (labels 10 6).rep ≅ E6.J := SimpleClass.repOfIso E6.J
    exact e6_unique_of_separable B E6.algebra sb E6.etale.1.2
      (e ≪≫ biprod.mapIso (Iso.refl _) t.symm) e.symm
  · exact ⟨E7.algebra,E7.separable,E7.connected,E7.rank,
      iso_of_induction_support (by decide) E7.algebra E7.separable E7.connected E7.mult
        e7Induction e7Sections e7Sections_left (by decide +kernel) e7_gram⟩
  · exact ⟨E8.algebra,E8.etale.1.2,E8.etale.2,E8.rank,
      iso_of_induction_support (by decide) E8.algebra E8.etale.1.2 E8.etale.2 E8.mult
        e8Induction e8Sections e8Sections_left (by decide +kernel) e8_gram⟩

theorem model_ranks {G : RootedGraph.{u}} (hk : 1 ≤ k) (shape : ∃ p, G.IsADEAt p (k+2)) :
    IsModuleRank k (Fintype.card G.V) := by
  unfold IsModuleRank
  rw [Nat.even_iff]
  rcases RootedGraph.ade_shapes shape (by omega) with
    ⟨r,_⟩|⟨n,h,r⟩|⟨h,r⟩|⟨h,r⟩|⟨h,r⟩
  · omega
  all_goals have := h.card; omega

end CatLib.SlTwo.SU2
