/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:23:58 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Coend
public import CatLib.TensorCategory.Center.EndExistence

/-! # Centralizing a functor with finite source

The target can be infinite. One projective generator and a basis of
its endomorphisms give a finite presentation of the coend.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category Limits
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] {D C : Type*} [Category* D] [Category* C]
    [Abelian D] [Linear k D] [FiniteAbelianCategory k D] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C]
    (A B : D ⥤ C) [A.Additive] [A.Linear k] [B.Additive] [B.Linear k]
    [∀ i : D, HasRightDual (B.obj i)]
    [PreservesFiniteColimits A]

include k in
theorem finite_universal : Nonempty (Universal A B) := by
  classical
  obtain ⟨P,proj,sep⟩ := FiniteAbelianCategory.exists_projective_separator (C := D) k
  have gen : GeneratesByFiniteSums P := fun X =>
    ⟨_, _, FiniteRightAdjoint.epi_basisDesc k P X sep⟩
  let b := Module.finBasis k (P ⟶ P)
  let V := (B.obj P)ᘁ ⊗ A.obj P
  let l := biproduct.desc (f := fun _ => V) (fun i => (B.map (b i))ᘁ ▷ A.obj P)
  let r := biproduct.desc (f := fun _ => V) (fun i => (B.obj P)ᘁ ◁ A.map (b i))
  let Q := coequalizer l r
  let q : V ⟶ Q := coequalizer.π l r
  let t := tensorLeftHomEquiv (A.obj P) (B.obj P) (B.obj P)ᘁ Q q
  have eq (i) : A.map (b i) ≫ t = t ≫ B.map (b i) ▷ Q := by
    apply (tensorLeftHomEquiv _ (B.obj P) (B.obj P)ᘁ Q).symm.injective
    rw [tensorLeftHomEquiv_symm_naturality,← slide]
    dsimp only [t]
    rw [Equiv.symm_apply_apply]
    simpa only [l,r,biproduct.ι_desc_assoc] using
      congrArg (biproduct.ι (fun _ => V) i ≫ ·) (coequalizer.condition l r).symm
  have h (a : P ⟶ P) : A.map a ≫ t = t ≫ (B ⋙ tensorRight Q).map a := by
    have e (i) : A.map (b i) ≫ t = t ≫ (B ⋙ tensorRight Q).map (b i) := eq i
    rw [← b.sum_repr a]
    simp only [Functor.map_sum,Functor.map_smul,Preadditive.sum_comp,Preadditive.comp_sum,
      Linear.smul_comp,Linear.comp_smul,e]
  obtain ⟨p,hp,_⟩ := TensorPresentation.existsUnique_natTrans P (F := A)
    (G := B ⋙ tensorRight Q) gen t h
  have qp : Family.coeff p P = q := by
    rw [Family.coeff,hp]
    exact Equiv.symm_apply_apply _ _
  refine ⟨⟨Q,p,fun N => ⟨?_,?_⟩⟩⟩
  · intro f g e
    have u := congrArg (fun s : Family A B N => s.coeff P) e
    rw [Family.post_coeff,Family.post_coeff,qp] at u
    exact (cancel_epi (coequalizer.π l r)).mp u
  · intro d
    have u : l ≫ d.coeff P = r ≫ d.coeff P := by
      apply biproduct.hom_ext'
      intro i
      dsimp only [l,r]
      rw [biproduct.ι_desc_assoc,biproduct.ι_desc_assoc]
      exact d.dinatural (b i)
    refine ⟨coequalizer.desc _ u,TensorPresentation.natTrans_ext P gen ?_⟩
    apply (tensorLeftHomEquiv _ (B.obj P) (B.obj P)ᘁ N).symm.injective
    change (Family.post p _).coeff P = d.coeff P
    rw [Family.post_coeff,qp]
    exact coequalizer.π_desc _ _

/-- Any right exact linear functor on a finite abelian category has
the required universal centralizer if its values admit right duals and
left tensoring in the target preserves finite colimits. -/
def finiteRelativeOfRightExact [∀ X : C, PreservesFiniteColimits (tensorLeft X)] [PreservesFiniteColimits B] : Relative B :=
  fun X => (finite_universal k (B ⋙ tensorLeft X) B).some

/-- In a rigid target the exactness of left tensoring is automatic. -/
def finiteRelative [LeftRigidCategory C] [PreservesFiniteColimits B] : Relative B :=
  finiteRelativeOfRightExact k B

end CatLib.HopfDouble
