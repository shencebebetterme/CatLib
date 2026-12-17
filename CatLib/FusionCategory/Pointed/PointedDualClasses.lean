/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:43:08 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.PointedDual
public import CatLib.FusionCategory.Pointed.AlternatingParameters

/-! # Pointed duals of twisted graded categories and alternating bicharacters -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory SemisimpleModuleModel SubgroupDatum
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  [IsAlgClosed k] [CharZero k] {h : IsAssociatorCocycle ω}
local notation "T" => TwistedGradedVec ω h

theorem SubgroupDatum.model_pointed_iff (P : SubgroupDatum h) :
    HasPointedDual (C := T) (k := k) (Quotient.mk _ P.model) ↔ P.Admissible := by
  let := P.regular_simple
  let : Nonempty (SimpleClass (RightModules P.alg.X)) :=
    ⟨SimpleClass.of (RightModules.regular P.alg.X)⟩
  let q := bimoduleMoritaDual k P.alg (GroupTheoreticalCategory.separable h P.H P.ψ P.law)
    (GradedVec.SubgroupAlgebra.semisimple_indecomposable h P.H P.ψ P.law).2
  exact (P.model.hasPointedDual_iff
    (D := GroupTheoreticalCategory h P.H P.ψ P.law) q).trans P.pointed_dual_iff

abbrev PointedDualClasses (h : IsAssociatorCocycle ω) :=
  {M : Classes k (TwistedGradedVec ω h) // HasPointedDual M}

namespace PointedDualClasses

theorem presentation (M : PointedDualClasses h) :
    ∃ P : SubgroupDatum h, P.Admissible ∧ Quotient.mk _ P.model = M.val := by
  obtain ⟨x,hx⟩ := (classification h).surjective M.val
  induction x using Quotient.inductionOn with
  | _ P =>
    rw [classification_mk] at hx
    exact ⟨P,P.model_pointed_iff.mp (hx.symm ▸ M.property),hx⟩

def parameters (M : PointedDualClasses h) : {R : DoubleTriple ω // R.Alternating} :=
  ⟨M.presentation.choose_spec.1.triple,M.presentation.choose_spec.1.alternating⟩

theorem parameters_eq_iff (M : PointedDualClasses h) {P : SubgroupDatum h} (s : P.Admissible) :
    M.parameters.val = s.triple ↔ M.val = Quotient.mk _ P.model := by
  let Q := M.presentation.choose
  have q : Q.Admissible := M.presentation.choose_spec.1
  have e : Quotient.mk _ Q.model = M.val := M.presentation.choose_spec.2
  change q.triple = s.triple ↔ _
  rw [q.triple_eq_iff s,← e,Quotient.eq]
  exact (Q.equivalent_iff P).symm

/-- The bijection in Naidu–Nikshych 1.3, on the group side. -/
def alternatingEquiv (h : IsAssociatorCocycle ω) :
    PointedDualClasses h ≃ {R : DoubleTriple ω // R.Alternating} := by
  apply Equiv.ofBijective parameters
  constructor
  · intro M N e
    apply Subtype.ext
    obtain ⟨P,s,hp⟩ := N.presentation
    exact ((M.parameters_eq_iff s).mp (by rw [e]; exact (N.parameters_eq_iff s).mpr hp.symm)).trans hp
  · intro R
    obtain ⟨P,s,e⟩ := exists_admissible h R.property
    let M : PointedDualClasses h := ⟨Quotient.mk _ P.model,P.model_pointed_iff.mpr s⟩
    exact ⟨M,Subtype.ext (((M.parameters_eq_iff s).mpr rfl).trans e)⟩

end PointedDualClasses
end CatLib.TwistedGradedVec
