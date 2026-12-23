/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 02:23:06 +08:00
-/
module

public import CatLib.FusionCategory.Composition.Kernel
public import CatLib.FusionCategory.Composition.Factors

/-! # Refining finite group extensions and equivariantizations by simple quotients -/

@[expose] public section
noncomputable section
namespace CatLib.FusionSeries
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open FusionCenter FusionGrading
attribute [local instance] neutralFusionCategory centerRigid FusionCategory.center
  neutralCarriersFusion ClosedSimpleClasses.fusionCategory Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 90000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C D : Type (u+1)} [Category.{u} C] [FusionCategory k C]
  [Category.{u} D] [FusionCategory k D]
  {G : Type u} [Group G]


variable {s t : List Factor.{u}}

theorem GroupSeries.refine (p : GroupSeries G s) [Fintype (SimpleClass C)]
    (γ : FusionGrading k C G) (h : γ.IsFaithful) (q : Composition k (γ.Component 1) t) :
    Composition k C (s ++ t) := by
  induction p generalizing C with
  | trivial =>
    let J := (γ.component k C 1).ι
    let : J.EssSurj := ⟨fun X => ⟨⟨X,fun _ _ => Subsingleton.elim _ _⟩,⟨Iso.refl _⟩⟩⟩
    let : J.IsEquivalence :=
      { full := inferInstance, faithful := inferInstance, essSurj := inferInstance }
    let hJ : J.Monoidal := inferInstance
    let : J.asEquivalence.functor.Monoidal := hJ
    let lJ : J.Linear k := inferInstance
    let : J.asEquivalence.functor.Linear k := lJ
    exact q.transfer (HaveEquivalentCenters.ofTensorEquivalence J.asEquivalence)
  | step f hf _ ih =>
    let := SimpleClass.fintype k ((coarsen γ f).Component 1)
    have tail := ih (kernelGrading γ f) (kernel_faithful γ f h)
      (q.transfer (kernel_centers γ f).symm)
    exact .cons (extension (coarsen γ f) (hf.comp h)) tail

/-- Corollary 5.1 for any extension of a weakly group-theoretical fusion category. -/
theorem GroupSeries.factors_extension (p : GroupSeries G s) [Fintype (SimpleClass C)]
    (γ : FusionGrading k C G) (h : γ.IsFaithful)
    (w : IsWeaklyGroupTheoreticalFusion k (γ.Component 1)) :
    factors (γ.weaklyGroupTheoretical h w) = (s : Multiset Factor) + factors w :=
  (p.refine γ h (exists_composition w).choose_spec).factors_eq _

theorem GroupSeries.length_extension (p : GroupSeries G s) [Fintype (SimpleClass C)]
    (γ : FusionGrading k C G) (h : γ.IsFaithful)
    (w : IsWeaklyGroupTheoreticalFusion k (γ.Component 1)) :
    length (γ.weaklyGroupTheoretical h w) = s.length + length w := by
  simp only [length,p.factors_extension γ h w,Multiset.card_add,Multiset.coe_card]

open CategoricalGroupAction
variable [Fintype G] [CategoricalGroupAction G C] [TensorGroupAction k G C]

/-- The equivariantization has the same factors as its graded Morita partner. -/
theorem GroupSeries.factors_equivariantization (p : GroupSeries G s)
    (w : IsWeaklyGroupTheoreticalFusion k C) :
    factors (IsWeaklyGroupTheoreticalFusion.equivariantization k G C w) =
      (s : Multiset Factor) + factors w := by
  obtain ⟨B,z,γ,hf,e,⟨_⟩,_⟩ := EquivariantObject.exists_graded_partner k G C
  let := SimpleClass.fintype k B.carrier
  have q := (exists_composition w).choose_spec.transfer (HaveEquivalentCenters.ofTensorEquivalence e)
  exact ((p.refine γ hf q).transfer z.symm).factors_eq _

theorem GroupSeries.length_equivariantization (p : GroupSeries G s)
    (w : IsWeaklyGroupTheoreticalFusion k C) :
    length (IsWeaklyGroupTheoreticalFusion.equivariantization k G C w) =
      s.length + length w := by
  simp only [length,p.factors_equivariantization w,Multiset.card_add,Multiset.coe_card]

end CatLib.FusionSeries
