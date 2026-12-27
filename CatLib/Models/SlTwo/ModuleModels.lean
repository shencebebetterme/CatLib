/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:41:02 +08:00
-/
module

public import CatLib.Models.SlTwo.EvenLevelAlgebra
public import CatLib.Models.SlTwo.E6Extension
public import CatLib.FusionCategory.Frobenius.DynkinIso

/-! # Models for the A, D and E₆ module categories

For each rank we produce a connected separable algebra whose multiplication
is determined by its carrier up to isomorphism. For the odd D diagrams the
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

theorem model_of_rank (ranks : r=k+1 ∨ (4≤k ∧ Even k ∧ r=k/2+2) ∨ (k=10 ∧ r=6)) :
    ∃ A : Mon (SU2 k), IsSeparableAlgebraObject A.X ∧
      Module.finrank ℂ (𝟙_ (SU2 k) ⟶ A.X) = 1 ∧
      Nat.card (SimpleClass (RightModules A.X)) = r ∧
      ∀ B : Mon (SU2 k), IsSeparableAlgebraObject B.X →
        Module.finrank ℂ (𝟙_ (SU2 k) ⟶ B.X) = 1 → Nonempty (B.X ≅ A.X) → Nonempty (B ≅ A) := by
  rcases ranks with rfl|⟨pos,even,rfl⟩|⟨rfl,rfl⟩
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

theorem model_ranks {G : RootedGraph.{u}} (hk : 1 ≤ k) (shape : ∃ p, G.IsADEAt p (k+2))
    (seven : k ≠ 16 ∨ Fintype.card G.V ≠ 7) (eight : k ≠ 28 ∨ Fintype.card G.V ≠ 8) :
    Fintype.card G.V=k+1 ∨ (4≤k ∧ Even k ∧ Fintype.card G.V=k/2+2) ∨
      (k=10 ∧ Fintype.card G.V=6) := by
  rw [Nat.even_iff]
  rcases RootedGraph.ade_shapes shape (by omega) with
    ⟨r,_⟩|⟨n,h,r⟩|⟨h,r⟩|⟨h,r⟩|⟨h,r⟩
  · omega
  all_goals have := h.card; omega

end CatLib.SlTwo.SU2
