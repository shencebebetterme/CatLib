/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 12:17:42 +08:00
-/
module

public import CatLib.TensorCategory.Module.MixedRankOne
public import CatLib.TensorCategory.Module.ExactPairRankOne
public import CatLib.TensorCategory.ExactSequence.Embedding

/-! # Restriction across a tensor embedding and a faithful module functor -/

@[expose] public section
noncomputable section
namespace CatLib.MixedRankOne
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open Functor.LaxLeftLinear DualModuleCategory RightExactModuleFunctor
open scoped MonoidalLeftAction
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {A M W : Type*}
    [Category* A] [Category* M] [Category* W] [FiniteTensorCategory k A]
    [Abelian M] [Linear k M] [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [Abelian W] [Linear k W]
    {B : Type*} [Category* B] [FiniteTensorCategory k B] [IsAlgClosed k]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    [MonoidalLeftAction B W] [LinearModuleCategory B W k]
open RestrictAction

variable {P : M} {K : RightExactModuleFunctor A M A k}
    (c : AdjunctionData (orbitModuleFunctor (C := A) k P) K)
    (J : letI := RestrictAction.action i W; RightExactModuleFunctor A M W k)
    {H : RightExactModuleFunctor B W B k}

/-- For a faithful module functor J, the comparison i[P,n] → [JP,Jn] is
monic. Test its kernel on objects in the embedded tensor category. -/
theorem mono_comparison :
    letI := RestrictAction.action i W
    ∀ (_d : AdjunctionData (orbitModuleFunctor (C := B) k (J.obj.toFunctor.obj P)) H),
    J.obj.toFunctor.Faithful → ∀ n : M,
    Mono (_d.adj.homEquiv (i.obj (K.obj.toFunctor.obj n)) (J.obj.toFunctor.obj n)
      (μₗ J.obj.toFunctor (K.obj.toFunctor.obj n) P ≫ J.obj.toFunctor.map (c.adj.counit.app n))) := by
  let := RestrictAction.action i W
  intro d fj n
  let U := K.obj.toFunctor.obj n
  let q := d.adj.homEquiv (i.obj U) (J.obj.toFunctor.obj n)
    (μₗ J.obj.toFunctor U P ≫ J.obj.toFunctor.map (c.adj.counit.app n))
  apply Abelian.mono_of_kernel_ι_eq_zero
  have h : i.essImage (kernel q) :=
    (TensorFunctor.image_subcategory k i).subquotient
      ⟨kernel q,kernel.ι q,𝟙 _,inferInstance,inferInstance⟩ ⟨U,⟨Iso.refl _⟩⟩
  obtain ⟨Y,⟨e⟩⟩ := h
  obtain ⟨g,hg⟩ := i.map_surjective (e.hom ≫ kernel.ι q)
  let L := J.obj.toFunctor
  have z : i.map g ≫ q = i.map (0 : Y ⟶ U) ≫ q := by
    rw [hg,Category.assoc,kernel.condition,i.map_zero,zero_comp,comp_zero]
  have eq (f : Y ⟶ U) :
      (d.adj.homEquiv (i.obj Y) (L.obj n)).symm (i.map f ≫ q) =
        μₗ L Y P ≫ L.map ((c.adj.homEquiv Y n).symm f) := by
    rw [d.adj.homEquiv_naturality_left_symm]
    unfold q
    rw [Equiv.symm_apply_apply]
    change (f ⊵ₗ L.obj P) ≫ μₗ L U P ≫ L.map _ = _
    rw [μₗ_naturality_left_assoc,← L.map_comp, c.adj.homEquiv_counit]
    rfl
  have eqg : g = 0 := by
    apply (c.adj.homEquiv Y n).symm.injective
    apply J.obj.toFunctor.map_injective
    apply (cancel_epi (μₗ L Y P)).mp
    exact (eq g).symm.trans ((congrArg _ z).trans (eq _))
  apply (cancel_epi e.hom).mp
  rw [comp_zero]
  exact hg.symm.trans (by rw [eqg,i.map_zero])

include c in
/-- Comparison of the two rank-one functors along J. -/
theorem mono_generator :
    letI := RestrictAction.action i W
    letI := linearOfTensorFunctor i W k
    ∀ (_d : AdjunctionData (orbitModuleFunctor (C := B) k (J.obj.toFunctor.obj P)) H),
    J.obj.toFunctor.Faithful → ∀ Z : W,
    ∃ f : generator K Z ⟶ (precompose W J).obj
      ((dualTensorFunctor k i W).obj (rankOne H Z)).unmop, Mono f := by
  let := RestrictAction.action i W
  let := linearOfTensorFunctor i W k
  intro d fj Z
  let T := rankOne H Z
  let U := ((dualTensorFunctor k i W).obj T).unmop
  let b := (d.precomposeAdjunction W).unit.app (orbitModuleFunctor (C := B) k Z)
  let v : orbitModuleFunctor (C := A) k Z ⟶
      (precompose W (orbitModuleFunctor (C := A) k P)).obj ((precompose W J).obj U) :=
    ObjectProperty.homMk (orbitMap i (X := J.obj.toFunctor.obj P) (Z := Z) T.unmop.obj b.hom ≫
      ModuleFunctor.whiskerRight (orbit J.obj P) U.obj ≫
      (ModuleFunctor.compAssoc (actionRightModuleFunctor P) J.obj U.obj).hom)
  let f : generator K Z ⟶ (precompose W J).obj U :=
    ((c.precomposeAdjunction W).homEquiv _ _).symm v
  have mon (n : M) : Mono (f.hom.hom.app n) := by
    let X := K.obj.toFunctor.obj n
    let L := J.obj.toFunctor
    let u := μₗ L X P
    let w := L.map (c.adj.counit.app n)
    let q := d.adj.homEquiv (i.obj X) (L.obj n) (u ≫ w)
    have eq : f.hom.hom.app n = q ⊵ₗ Z := by
      change ((𝟙 _ ≫ d.adj.unit.app (i.obj X) ⊵ₗ Z ≫ 𝟙 _) ≫
          H.obj.toFunctor.map u ⊵ₗ Z ≫ 𝟙 _) ≫
          (𝟙 _ ≫ H.obj.toFunctor.map w ⊵ₗ Z ≫ 𝟙 _) = _
      unfold q
      rw [d.adj.homEquiv_unit,H.obj.toFunctor.map_comp]
      simp only [Category.id_comp,Category.comp_id,Category.assoc,comp_actionHomLeft]
    rw [eq]
    let : Mono q := mono_comparison i c J d fj n
    exact inferInstanceAs (Mono ((actionRight B Z).map q))
  refine ⟨f,⟨?_⟩⟩
  intro R a b h
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext n
  apply (cancel_mono (f.hom.hom.app n)).mp
  exact congrArg (fun t : R ⟶ (precompose W J).obj U => t.hom.hom.app n) h

/-- A mixed form of dual dominance. Given a faithful A-linear J : M → W,
postcomposition with restricted B-module endofunctors of W generates every
right exact A-linear functor M → W. Only M over A and W over B must be exact. -/
theorem dominant [FiniteAbelianCategory k M] (ex : IsExactModuleAction A M)
    (ew : IsExactModuleAction B W) :
    letI := RestrictAction.action i W
    J.obj.toFunctor.Faithful →
    ∀ G : RightExactModuleFunctor A M W k, ∃ X : DualModuleCategory B W k,
      IsSubquotientOf G ((precompose W J).obj ((dualTensorFunctor k i W).obj X).unmop) := by
  let := RestrictAction.action i W
  let := linearOfTensorFunctor i W k
  intro fj G
  obtain ⟨p,_,sep⟩ := FiniteAbelianCategory.exists_projective_separator (C := M) k
  let a := orbitRightAdjointData k ex p
  let b := orbitRightAdjointData k ew (J.obj.toFunctor.obj p)
  obtain ⟨f,mf⟩ := mono_generator i a.2 J b.2 fj (G.obj.toFunctor.obj p)
  exact ⟨rankOne b.1 _,_,f,cover a.2 G,mf,cover_epi a.2 sep G⟩

end CatLib.MixedRankOne
