/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:19:53 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.MultiplicityThree
public import CatLib.Classification.RankFour.IzumiXu.MultiplicitySix
public import CatLib.FusionCategory.FusionMultiplicity.Recognition
public import CatLib.Models.IzumiXu.Galois.Orbit

/-! # Tensor recognition for both nonintegral C₃ near-group rules -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification
open CategoryTheory FusionMultiplicity
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable (s : Branch)

open TensorCategory

/-- Classification of all solutions on fixed vertex spaces, requiring
only rigidity of the category they define. -/
theorem recoupling_model (R : Solution s) [RigidCategory R.Space] :
    ∃ σ : ℂ ≃+* ℂ, IsTensorEquivalent ℂ R.Space (Galois.Space s σ) := by
  cases s
  · exact complete_three.recoupling R
  · exact complete_six.recoupling R

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- Every complex fusion category with the given C₃ near-group rule
is tensor equivalent to an actual conjugate of the Izumi–Xu model.
No braiding, pivotal structure or unitarity is assumed. -/
theorem recognize (e : Label ≃ SimpleClass C)
    (tab : categoryTable ℂ e = (row s).table) :
    ∃ σ : ℂ ≃+* ℂ, IsTensorEquivalent ℂ C (Galois.Space s σ) := by
  have mult (i j k : Label) :
      fusionMultiplicity ℂ (e (ordering.symm i)).rep (e (ordering.symm j)).rep
        (e (ordering.symm k)).rep = Fintype.card {a // (rules s).allows i j k a} := by
    change categoryTable ℂ e (ordering.symm i) (ordering.symm j) (ordering.symm k) = _
    rw [tab,← catalog s]
    change categoryTable ℂ (labels s) (ordering (ordering.symm i)) (ordering (ordering.symm j))
      (ordering (ordering.symm k)) = _
    rw [ordering.apply_symm_apply,ordering.apply_symm_apply,ordering.apply_symm_apply,table]
    exact ((channels s).slots_card i j k).symm
  obtain ⟨R,⟨rig⟩,u⟩ := (rules s).exists_equivalent_of_multiplicities ℂ
    (ordering.symm.trans e) mult
  obtain ⟨σ,g⟩ := recoupling_model s R
  exact ⟨σ,u.symm.trans g⟩

/-- The two Boolean parameters describe exactly once each unmarked
tensor class, uniformly over object and morphism universes. -/
theorem exists_unique (e : Label ≃ SimpleClass C)
    (tab : categoryTable ℂ e = (row s).table) :
    ∃! b : Bool × Bool,
      IsTensorEquivalent ℂ (Galois.Space s (Galois.automorphism s b)) C := by
  obtain ⟨σ,g⟩ := recognize s e tab
  obtain ⟨b,p,u⟩ := Galois.normal_form s σ
  exact ⟨b,p.symm.trans g.symm,fun c t => u c (g.symm.trans t.symm)⟩

end CatLib.IzumiXu.Classification
