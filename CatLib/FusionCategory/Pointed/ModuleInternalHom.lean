/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 11:18:57 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.ModuleOrbits
public import CatLib.Models.GradedVec.LineVectors
public import CatLib.Models.GradedVec.SupportedLines
public import CatLib.TensorCategory.Module.FusionInternalHom

/-! # Internal Homs of simple objects over Vec_G^ω

The degree-g part of [m,n] is Hom(k_g · m,n). In particular, for simple objects
over an algebraically closed field, the degrees of [m,m] form the stabilizer of
[m] and every nonzero component is a line. See EGNO, *Tensor Categories*, §7.4.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
universe u
variable {k G : Type u} [Field k] [Group G] {ω : G → G → G → kˣ} {hω : IsAssociatorCocycle ω}
local notation "T" => TwistedGradedVec ω hω
variable {M : Type*} [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction (TwistedGradedVec ω hω) M]

/-- Evaluate the representing isomorphism on k_g to compute [m,n]_g ≃ₗ Hom(k_g · m,n). -/
def internalHomComponent {m n : M} {H : T} (rep : ModuleInternalHom T m n H)
    [(actionRight T m).Additive] [(actionRight T m).Linear k] (g : G) :
    ((show GradedVec k G from H).obj.obj ⟨g⟩) ≃ₗ[k] (homogeneousLine ω hω g ⊙ₗ m ⟶ n) := by
  let ev : (homogeneousLine ω hω g ⟶ H) ≃ₗ[k] ((show GradedVec k G from H).obj.obj ⟨g⟩) :=
    GradedVec.fromLineLinearEquiv (show GradedVec k G from H) g
  exact ev.symm.trans (ModuleInternalHom.actingHomLinearEquiv (C := T) k rep (homogeneousLine ω hω g))

/-- For simple modules, dim [i,j]_g is 1 when g • i = j and 0 otherwise. -/
theorem internalHomComponent_finrank [LocallyFinite k M] [IsAlgClosed k]
    (i j : SimpleClass M) {H : T} (rep : ModuleInternalHom T i.rep j.rep H)
    [(actionRight T i.rep).Additive] [(actionRight T i.rep).Linear k] (g : G) :
    letI := simpleAction ω hω M
    Module.finrank k ((show GradedVec k G from H).obj.obj ⟨g⟩) = if g • i = j then 1 else 0 := by
  let := simpleAction ω hω M
  exact ((internalHomComponent rep g).trans
    (Linear.homCongr k (simpleActionRep ω hω M g i).symm (Iso.refl j.rep))).finrank_eq.trans
    (simpleClass_hom_finrank k (g • i) j)

/-- The support of the actual internal End object [i,i] is exactly Stab_G(i). -/
theorem internalEnd_support [LocallyFinite k M] [IsAlgClosed k]
    (i : SimpleClass M) {H : T} (rep : ModuleInternalHom T i.rep i.rep H)
    [(actionRight T i.rep).Additive] [(actionRight T i.rep).Linear k] :
    letI := simpleAction ω hω M
    GradedVec.support k G (show GradedVec k G from H).obj = (MulAction.stabilizer G i : Set G) := by
  let := simpleAction ω hω M
  ext g
  change Nontrivial ((show GradedVec k G from H).obj.obj ⟨g⟩) ↔ g • i = i
  rw [← Module.finrank_pos_iff (R := k), internalHomComponent_finrank i i rep g]
  split <;> simp_all

/-- A representing internal End has finite support, so Stab_G(i) is finite even
if the grading group itself is infinite. -/
theorem finite_stabilizer_of_internalEnd [LocallyFinite k M] [IsAlgClosed k]
    (i : SimpleClass M) {H : T} (rep : ModuleInternalHom T i.rep i.rep H)
    [(actionRight T i.rep).Additive] [(actionRight T i.rep).Linear k] :
    letI := simpleAction ω hω M
    (MulAction.stabilizer G i : Set G).Finite := by
  let := simpleAction ω hω M
  rw [← internalEnd_support i rep]
  exact (show GradedVec k G from H).property.1

/-- As a graded object the internal End is ⨁_{g∈Stab(i)} k_g. -/
def internalEndIsoStabilizer [LocallyFinite k M] [IsAlgClosed k]
    (i : SimpleClass M) {H : T} (rep : ModuleInternalHom T i.rep i.rep H)
    [(actionRight T i.rep).Additive] [(actionRight T i.rep).Linear k] :
    letI := simpleAction ω hω M
    H ≅ (GradedVec.supportedLines k (MulAction.stabilizer G i) (finite_stabilizer_of_internalEnd i rep) : T) := by
  let := simpleAction ω hω M
  exact GradedVec.isoSupportedLines k (show GradedVec k G from H) _ (finite_stabilizer_of_internalEnd i rep)
    (internalHomComponent_finrank i i rep)

end CatLib.TwistedGradedVec
