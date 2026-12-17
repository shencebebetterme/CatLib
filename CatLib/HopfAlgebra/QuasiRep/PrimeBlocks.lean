/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:32:42 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PrimePowerTransfer
public import CatLib.HopfAlgebra.QuasiRep.GlobalDimension
public import CatLib.HopfAlgebra.FiniteModuleRep.SemisimpleBlocks
public import CatLib.TensorCategory.Tannaka.FiberDimension

/-! # The algebra of a semisimple quasi-Hopf algebra of prime dimension

The forgetful quasi-fiber functor still computes the dimension character.
Wedderburn's formula and EGNO 9.14.5 therefore make every simple block a
line. This is the first step of Corollary 9.14.6.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasiBialgebra
open CategoryTheory MonoidalCategory Module FiniteModuleRep
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {k : Type} {H : Type*} [Field k] [IsAlgClosed k] [Ring H] [Algebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H] {Q : QuasiBialgebra k H}
    (s : QuasiAntipode Q) (bij : Function.Bijective s.S)
local notation "RepH" => FiniteModuleRep k H
local notation "F" => FiniteModuleRep.forget k H

namespace IsQuasiHopf

/-- The fusion structure of the category of modules over a semisimple quasi-Hopf algebra. -/
abbrev fusion : FusionCategory k RepH := by
  let := s.finiteTensorCategory bij
  let := FiniteAbelianCategory.finite_simples (k := k) (C := RepH)
  have q : Q.IsQuasiHopf := ⟨s, bij⟩
  exact FusionCategory.ofSemisimple k RepH (q.semisimple_iff_rep.mp inferInstance)
    Q.ringCategory.unit_scalars

include s bij in
theorem fusion_rank (V : RepH) :
    letI := Q.monoidalCategory
    letI := Q.monoidalPreadditive
    letI := s.rigidCategory bij
    letI := Q.monoidalLinear
    letI := fusion s bij
    fusionFPDim k V = (finrank k V.V : ℝ) := by
  let := Q.monoidalCategory
  let := Q.monoidalPreadditive
  let := s.rigidCategory bij
  let := Q.monoidalLinear
  let := fusion s bij
  let K : RepH ⥤ FGModuleCat k :=
    { obj := fun X => ⟨(F).obj X,X.finite⟩
      map := fun f => InducedCategory.homMk ((F).map f)
      map_id := fun X => InducedCategory.hom_ext ((F).map_id X)
      map_comp := fun f g => InducedCategory.hom_ext ((F).map_comp f g) }
  let : K.Additive := ⟨fun {_ _ _ _} => InducedCategory.hom_ext (F).map_add⟩
  exact (fusionFPDim_map k K
    (fun _ _ => Iso.refl _) (Iso.refl _) V).symm.trans
      (FiniteVectorSpaces.fusionFPDim_eq_finrank k (K.obj V))

/-- Simultaneous evaluation on the simple representations. -/
def blocks (h : Q.IsQuasiHopf) :
    H ≃ₗ[k] (∀ i : SimpleClass RepH, Module.End k i.rep.V) :=
  letI := finiteAbelianOfLarge k H
  let e := Semisimple.componentsLinearEquiv k (split_of_isAlgClosed RepH k)
    (h.semisimple_iff_rep.mp inferInstance) (F) (F)
  (endAlgEquivOfLarge k H).toLinearEquiv.trans <| (End.linearEquiv (X := F) (R := k)).trans <|
    e.trans (LinearEquiv.piCongrRight fun _ => ModuleCat.homLinearEquiv)

include s bij in
theorem fusion_dimension :
    letI := Q.monoidalCategory
    letI := Q.monoidalPreadditive
    letI := s.rigidCategory bij
    letI := Q.monoidalLinear
    letI := fusion s bij
    fusionGlobalFPDim (C := RepH) k = (finrank k H : ℝ) := by
  let := Q.monoidalCategory
  let := Q.monoidalPreadditive
  let := s.rigidCategory bij
  let := Q.monoidalLinear
  let := fusion s bij
  let h : Q.IsQuasiHopf := ⟨s, bij⟩
  let := SimpleClass.fintype k RepH
  have dim : finrank k H = ∑ i : SimpleClass RepH, (finrank k i.rep.V)^2 := by
    rw [h.blocks.finrank_eq, Module.finrank_pi_fintype]
    simp [Module.finrank_linearMap, pow_two]
  unfold fusionGlobalFPDim
  rw [dim]
  push_cast
  exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (fusion_rank s bij i.rep)

theorem commute_of_prime [CharZero k] (h : Q.IsQuasiHopf)
    (hp : (finrank k H).Prime) (a b : H) : Commute a b := by
  obtain ⟨t, ht⟩ := h
  let := Q.monoidalCategory
  let := Q.monoidalPreadditive
  let := t.rigidCategory ht
  let := Q.monoidalLinear
  let := fusion t ht
  let := SimpleClass.fintype k RepH
  have pt := FusionGrading.pointed_of_prime_globalFPDim_of_charZero (C := RepH) k hp (fusion_dimension t ht)
  have q : Q.IsQuasiHopf := ⟨t, ht⟩
  apply q.blocks.injective
  funext i
  apply LinearMap.ext
  intro x
  have d := fusionFPDim_rep_of_invertible k i (pt i.rep inferInstance)
  rw [fusion_rank t ht] at d
  have one : finrank k i.rep.V = 1 := by exact_mod_cast d
  obtain ⟨c, eq, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one one (i.rep.ρ a)
  have ev (z : H) : q.blocks z i x = i.rep.ρ z x := endAlgEquivOfLarge_apply k H z i.rep x
  change q.blocks (a*b) i x = q.blocks (b*a) i x
  simp only [ev, map_mul, Module.End.mul_apply, eq, LinearMap.smul_apply, LinearMap.id_apply, map_smul]

end IsQuasiHopf
end CatLib.QuasiBialgebra