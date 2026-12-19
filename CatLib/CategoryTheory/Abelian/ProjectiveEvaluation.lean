/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:05:31 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.FiniteCopowerFunctor
public import CatLib.CategoryTheory.Abelian.RightExactFunctorSums
public import CatLib.CategoryTheory.Abelian.Subquotients
public import CatLib.CategoryTheory.Abelian.Finite
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Evaluating right exact functors at a projective object -/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveEvaluation
open CategoryTheory Limits Opposite FiniteCopower
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 600000
universe l v
set_option backward.isDefEq.respectTransparency false
variable (k : Type l) [Field k] {M N : Type*} [Category.{v} M] [Category.{v} N]
    [Abelian M] [Linear k M] [LocallyFinite k M] [Abelian N] [Linear k N]
    (P : M) [Projective P] (n : N)
set_option quotPrecheck false
local notation "V" => (linearCoyoneda k M).obj (op P)

/-- The linear Yoneda probe Hom(P,−) ⊗ n is right exact for projective P. -/
def probe : RightExactLinearFunctor k M N := by
  let (x : M) : Module.Finite k ((V).obj x) := inferInstanceAs (Module.Finite k (P ⟶ x))
  let : PreservesFiniteColimits (V) := linearCoyoneda_preservesFiniteColimits_of_projective k P
  exact ⟨ofFunctor k (V) n,⟨(inferInstance : PreservesFiniteColimits (ofFunctor k (V) n)),inferInstance⟩⟩

def column : n ⟶ (probe k P n).obj.obj P := ι k (P ⟶ P) n (𝟙 P)

variable {k P n} {F G : RightExactLinearFunctor k M N}

/-- A map into the value at P determines a map from the probe. -/
def extend (f : n ⟶ F.obj.obj P) : probe k P n ⟶ F := by
  let (x : M) : Module.Finite k ((V).obj x) := inferInstanceAs (Module.Finite k (P ⟶ x))
  let : F.obj.Linear k := F.property.2
  let : F.obj.Additive := rightExactFunctor_le_additiveFunctor _ _ _ F.property.1
  let d (x : M) : (V).obj x →ₗ[k] (n ⟶ F.obj.obj x) :=
    (Linear.leftComp k _ f).comp (F.obj.mapLinearMap k)
  exact ObjectProperty.homMk {
    app := fun x => desc k (d x)
    naturality := by
      intro x y u
      apply FiniteCopower.hom_ext k
      intro v
      change ι k _ _ v ≫ (ofFunctor k (V) n).map u ≫ desc k (d y) =
        ι k _ _ v ≫ desc k (d x) ≫ F.obj.map u
      rw [ι_ofFunctor_map_assoc,ι_desc,ι_desc_assoc]
      change f ≫ F.obj.map (v ≫ u) = (f ≫ F.obj.map v) ≫ F.obj.map u
      rw [F.obj.map_comp,Category.assoc] }

theorem column_extend (f : n ⟶ F.obj.obj P) :
    column k P n ≫ (extend (F := F) f).hom.app P = f := by
  let : F.obj.Linear k := F.property.2
  let : F.obj.Additive := rightExactFunctor_le_additiveFunctor _ _ _ F.property.1
  change ι k (P ⟶ P) n (𝟙 P) ≫ desc k ((Linear.leftComp k _ f).comp
    (F.obj.mapLinearMap k (X := P) (Y := P))) = _
  rw [ι_desc]
  change f ≫ F.obj.map (𝟙 P) = f
  rw [F.obj.map_id,Category.comp_id]

theorem probe_ext {f g : probe k P n ⟶ F}
    (eq : column k P n ≫ f.hom.app P = column k P n ≫ g.hom.app P) : f = g := by
  apply ObjectProperty.hom_ext
  ext x
  let (x : M) : Module.Finite k ((V).obj x) := inferInstanceAs (Module.Finite k (P ⟶ x))
  apply FiniteCopower.hom_ext k
  intro v
  have t : column k P n ≫ (probe k P n).obj.map v = ι k ((V).obj x) n v := by
    change ι k ((V).obj P) n (𝟙 P) ≫ (ofFunctor k (V) n).map v = _
    rw [ι_ofFunctor_map]
    exact congrArg (ι k (P ⟶ x) n) (Category.id_comp v)
  rw [← t,Category.assoc,Category.assoc,f.hom.naturality,g.hom.naturality,
    ← Category.assoc,← Category.assoc,eq]

/-- Evaluation at P preserves monomorphisms, even though kernels of
right exact functors need not be pointwise kernels. -/
theorem mono_app (p : F ⟶ G) [Mono p] (P : M) [Projective P] : Mono (p.hom.app P) := by
  constructor
  intro n f g e
  have eq : extend (F := F) f = extend (F := F) g := by
    apply (cancel_mono p).mp
    apply probe_ext
    change column k P n ≫ (extend (F := F) f).hom.app P ≫ p.hom.app P =
      column k P n ≫ (extend (F := F) g).hom.app P ≫ p.hom.app P
    rw [← Category.assoc,← Category.assoc,column_extend,column_extend,e]
  exact (column_extend (F := F) f).symm.trans
    ((congrArg (fun t : probe k P n ⟶ F => column k P n ≫ t.hom.app P) eq).trans
      (column_extend (F := F) g))

variable (k) in
/-- The Yoneda probes at projective pairs are projective among right exact functors. -/
theorem projective
    (P : M) [Projective P] (n : N) [Projective n] : Projective (probe k P n) := by
  constructor
  intro X Y f p ep
  let := ((rightExactLinear k M N).ι ⋙ (evaluation M N).obj P).map_epi p
  let u := column k P n ≫ f.hom.app P
  have e : Epi (p.hom.app P) := this
  refine ⟨extend (F := X) (Projective.factorThru u (p.hom.app P)),?_⟩
  apply probe_ext
  change column k P n ≫ (extend (F := X) _).hom.app P ≫ p.hom.app P = _
  rw [← Category.assoc,column_extend]
  exact Projective.factorThru_comp _ _

/-- A dominant functor into right exact functors remains dominant on
evaluation at each nonzero projective. -/
theorem dominant {B : Type*} [Category* B] {D : B ⥤ RightExactLinearFunctor k M N}
    (d : IsDominant D) (P : M) [Projective P] (nz : ¬ IsZero P) :
    IsDominant (D ⋙ (rightExactLinear k M N).ι ⋙ (evaluation M N).obj P) := by
  intro n
  obtain ⟨X,Z,j,p,mj,ep⟩ := d (probe k P n)
  obtain ⟨a,ha⟩ := Module.Projective.exists_dual_eq_one k
    (show 𝟙 P ≠ 0 from mt (IsZero.iff_id_eq_zero _).mpr nz)
  let q := π k (P ⟶ P) n a
  have t : column k P n ≫ q = 𝟙 n := by simp [column,q,pair,ha]
  have qe : Epi q := epi_of_epi_fac t
  have pe : Epi (p.hom.app P) := ((rightExactLinear k M N).ι ⋙ (evaluation M N).obj P).map_epi p
  exact ⟨X,_,j.hom.app P,p.hom.app P ≫ q,mono_app j P,epi_comp _ _⟩

end CatLib.ProjectiveEvaluation
