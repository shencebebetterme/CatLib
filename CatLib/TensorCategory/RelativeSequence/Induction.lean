/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 11:55:03 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Evaluation

/-! # Induction along a relative exact sequence -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace RelativeSequence
open ModuleWeight ModuleInternalHom

universe l v
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C M N)
open scoped MonoidalRightAction CategoryTheory.Prod
open Functor.LaxLeftLinear Functor.LeftLinear
variable (lin : letI := RestrictAction.action i N; (slice T).LeftLinear A)

variable [i.Full] (h : Closed i T)

omit [FiniteAbelianCategory k M]
  [LinearModuleCategory A M k] [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full] in
theorem translated_separator (tr : TransitiveAction B N) {q : M} (nz : ¬ IsZero q)
    {p : B} (gp : GeneratesByFiniteSums p) :
    IsSeparator (p ⊙ₗ (slice T).obj q) := by
  apply (Preadditive.isSeparator_iff _).mpr
  intro X Y f test
  let m := (slice T).obj q
  let F := actionRight B m
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  obtain ⟨Z,u,ep⟩ := (generator_iff_composition_factors k (ModuleWeight.exact k tr) m).mpr
    (fun j => tr m (slice_nonzero nz) j.rep) X
  apply (cancel_epi u).mp
  apply TensorPresentation.hom_ext_of_generates p F gp (X := Z)
  intro g
  rw [← Category.assoc,test,comp_zero,comp_zero]

def evaluations :
    letI := RestrictAction.right i B
    (pairing i T lin).obj.Evaluations := by
  letI := RestrictAction.right i B
  choose H t using fun m n : M => exists_rep (C := A) k m n
  let u := fun m n => (t m n).some
  refine { hom := H, ev := fun m n => (u m n).eval, factors := ?_,
           bijective := fun X Y m n => contract_bijective i T lin (u m n) h X Y }
  intro m n X g
  obtain ⟨a,ha⟩ := (u m n).homEquiv.surjective g
  exact ⟨a,((u m n).homEquiv_eq a).symm.trans ha⟩

variable (tr : TransitiveAction B N) (nz : ∃ m : M, ¬ IsZero m)
universe w

/-- The balanced functor (X,m) ↦ X ⊙ (𝟙 ⊠ m) exhibits C ⊠ M as
B ⊠_A M. The universal property is for all abelian targets. -/
def induction :
    letI := RestrictAction.right i B
    RelativeDeligneTensorProduct.{v,w} (C := A) (M := B) (N := M) (P := N) k := by
  letI := RestrictAction.right i B
  let p := (FiniteAbelianCategory.exists_projective_separator (C := B) k).choose
  let q := (FiniteAbelianCategory.exists_projective_separator (C := M) k).choose
  have hp : Projective p ∧ IsSeparator p := (FiniteAbelianCategory.exists_projective_separator k).choose_spec
  have hq : Projective q ∧ IsSeparator q := (FiniteAbelianCategory.exists_projective_separator k).choose_spec
  have nonzero : ¬ IsZero q := by
    intro z
    obtain ⟨m,hm⟩ := nz
    apply hm
    apply (IsZero.iff_id_eq_zero _).mpr
    exact (Preadditive.isSeparator_iff _).mp hq.2 (𝟙 m) (fun g => z.eq_of_src _ _)
  letI := hp.1
  letI := hq.1
  have gp : GeneratesByFiniteSums p := fun X => ⟨_,_,FiniteRightAdjoint.epi_basisDesc k p X hp.2⟩
  have gq : GeneratesByFiniteSums q := fun X => ⟨_,_,FiniteRightAdjoint.epi_basisDesc k q X hq.2⟩
  let V := (pairing i T lin).obj.toFunctor.obj (p,q)
  have s : IsSeparator V := translated_separator (T := T) tr nonzero gp
  letI : Projective V := ModuleWeight.exact k tr p hp.1 ((slice T).obj q)
  have gs : GeneratesByFiniteSums V := fun X => ⟨_,_,FiniteRightAdjoint.epi_basisDesc k V X s⟩
  exact BalancedBifunctor.Evaluations.ofGenerators (R := pairing i T lin) gp gq gs
    (evaluations i T lin h)

end RelativeSequence
end CatLib
