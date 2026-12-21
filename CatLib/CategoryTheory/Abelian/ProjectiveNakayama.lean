/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 16:32:20 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ProjectiveHomQuotient
public import CatLib.CategoryTheory.Abelian.FiniteRightAdjoint
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The Nakayama pairing on projectives of a finite abelian category

The base field is arbitrary and the input object need not be projective.
Realize the dual module on a projective generator, then pass to summands
of finite sums of the generator.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveNakayama
open CategoryTheory Category Limits Preadditive
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {k : Type*} [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [FiniteAbelianCategory k C]


structure Pair (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    (V D : C) where
  form (P : C) [Projective P] : (P ⟶ D) ≃ₗ[k] Module.Dual k (V ⟶ P)
  natural {P Q : C} [Projective P] [Projective Q] (f : P ⟶ Q) (g : Q ⟶ D) (x : V ⟶ P) :
    form P (f ≫ g) x = form Q g (x ≫ f)

variable (k) (G V : C) [Projective G]

theorem at_generator :
    ∃ (D : C) (e : (G ⟶ D) ≃ₗ[k] Module.Dual k (V ⟶ G)),
      ∀ (a : G ⟶ G) (f : G ⟶ D) (x : V ⟶ G), e (a ≫ f) x = e f (x ≫ a) := by
  let b := Module.finBasis k (Module.Dual k (V ⟶ G))
  let T (_ : Fin (Module.finrank k (Module.Dual k (V ⟶ G)))) := G
  let L : (G ⟶ ⨁ T) →ₗ[k] Module.Dual k (V ⟶ G) :=
    { toFun := fun f => ∑ j, (b j).comp (Linear.rightComp k V (f ≫ biproduct.π T j))
      map_add' := fun f g => by ext x; simp [LinearMap.sum_apply,Linear.rightComp,add_comp,comp_add,Finset.sum_add_distrib]
      map_smul' := fun r f => by ext x; simp [LinearMap.sum_apply,Linear.rightComp,Linear.smul_comp,Linear.comp_smul,Finset.mul_sum] }
  have gen (i) : L (biproduct.ι T i) = b i := by
    ext x
    simp [L,LinearMap.sum_apply,Linear.rightComp,biproduct.ι_π,apply_ite]
    exact congrArg (b i) (comp_id x)
  have onto : Function.Surjective L := by
    intro y
    refine ⟨∑ j, b.repr y j • biproduct.ι T j, ?_⟩
    simpa only [map_sum,map_smul,gen] using b.sum_repr y
  have nat (a : G ⟶ G) (f : G ⟶ ⨁ T) (x : V ⟶ G) : L (a ≫ f) x = L f (x ≫ a) := by
    simp [L,LinearMap.sum_apply,Linear.rightComp,assoc]
  obtain ⟨D,q,e,h,w⟩ := ProjectiveHom.realize_surjection L onto (by
    intro a f z
    ext x
    rw [nat,z]
    rfl)
  refine ⟨D,e,?_⟩
  intro a f x
  obtain ⟨t,rfl⟩ := Projective.factors f q
  rw [← assoc,w,w,nat]

omit [Projective G] in
include k in
theorem resolution (sep : IsSeparator G) (P : C) [Projective P] :
    ∃ (n : ℕ) (u : Fin n → (P ⟶ G)) (v : Fin n → (G ⟶ P)), ∑ i, u i ≫ v i = 𝟙 P := by
  let b := Module.finBasis k (G ⟶ P)
  let T (_ : Fin (Module.finrank k (G ⟶ P))) := G
  let p : (⨁ T) ⟶ P := biproduct.desc b
  let : Epi p := FiniteRightAdjoint.epi_basisDesc k G P sep
  obtain ⟨s,hs⟩ := Projective.factors (𝟙 P) p
  refine ⟨_,fun i => s ≫ biproduct.π T i,b,?_⟩
  conv_rhs => rw [← hs,← comp_id s,← biproduct.total]
  simp only [comp_sum,sum_comp,assoc,p,biproduct.ι_desc]


variable {k G V} {D : C}

omit [Projective G] in
theorem extend (sep : IsSeparator G) (e : (G ⟶ D) ≃ₗ[k] Module.Dual k (V ⟶ G))
    (nat : ∀ (a : G ⟶ G) (f : G ⟶ D) (x : V ⟶ G), e (a ≫ f) x = e f (x ≫ a))
    (P : C) [Projective P] :
    ∃ L : (P ⟶ D) ≃ₗ[k] Module.Dual k (V ⟶ P),
      ∀ (f : P ⟶ D) (x : V ⟶ G) (a : G ⟶ P), L f (x ≫ a) = e (a ≫ f) x := by
  obtain ⟨n,u,v,h⟩ := resolution k G sep P
  let L : (P ⟶ D) →ₗ[k] Module.Dual k (V ⟶ P) :=
    { toFun := fun f => ∑ i, (e (v i ≫ f)).comp (Linear.rightComp k V (u i))
      map_add' := fun f g => by ext x; simp [LinearMap.sum_apply,comp_add,Finset.sum_add_distrib]
      map_smul' := fun r f => by ext x; simp [LinearMap.sum_apply,Linear.comp_smul,Finset.mul_sum] }
  have app (f : P ⟶ D) (x : V ⟶ G) (a : G ⟶ P) : L f (x ≫ a) = e (a ≫ f) x := by
    have eq := congrArg (fun w => e (a ≫ w ≫ f) x) h
    simp only [sum_comp,comp_sum,map_sum,LinearMap.sum_apply,id_comp] at eq
    simp only [L,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sum_apply,LinearMap.comp_apply]
    change ∑ i, e (v i ≫ f) ((x ≫ a) ≫ u i) = _
    apply Eq.trans _ eq
    apply Finset.sum_congr rfl
    intro i _
    rw [assoc x,← nat,assoc,assoc (u i)]
  have inj : Function.Injective L := by
    intro f g t
    apply sep.def
    intro a
    apply e.injective
    ext x
    rw [← app,← app,t]
  have surj : Function.Surjective L := by
    intro w
    let f := ∑ i, u i ≫ e.symm (w.comp (Linear.rightComp k V (v i)))
    refine ⟨f,?_⟩
    ext x
    have ev (a : G ⟶ P) (y : V ⟶ G) : L f (y ≫ a) = w (y ≫ a) := by
      rw [app]
      unfold f
      rw [comp_sum,map_sum,LinearMap.sum_apply]
      have eq := congrArg (fun t => w (y ≫ a ≫ t)) h
      simp only [comp_sum,map_sum,comp_id] at eq
      convert eq using 1
      apply Finset.sum_congr rfl
      intro i _
      rw [← assoc,nat,LinearEquiv.apply_symm_apply]
      change w ((y ≫ a ≫ u i) ≫ v i) = _
      simp only [assoc]
    conv_lhs => rw [← comp_id x,← h,comp_sum,map_sum]
    simp only [← assoc x,ev]
    rw [← map_sum]
    simp only [assoc,← comp_sum,h,comp_id]
  exact ⟨LinearEquiv.ofBijective L ⟨inj,surj⟩,app⟩

theorem exists_pair (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C]
    [Linear k C] [FiniteAbelianCategory k C] (V : C) : ∃ D, Nonempty (Pair k V D) := by
  obtain ⟨G,hg,sep⟩ := FiniteAbelianCategory.exists_projective_separator k (C := C)
  obtain ⟨D,e,h⟩ := at_generator k G V
  let L (P : C) [Projective P] := (extend sep e h P).choose
  have a (P : C) [Projective P] := (extend sep e h P).choose_spec
  refine ⟨D,⟨L,?_⟩⟩
  intro P Q _ _ f g x
  obtain ⟨n,u,v,t⟩ := resolution k G sep P
  conv_lhs => rw [← comp_id x,← t,comp_sum,map_sum]
  conv_rhs => rw [← comp_id x,← t,comp_sum,sum_comp,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← assoc x,assoc _ (v i) f]
  exact (a P _ _ _).trans (by rw [← assoc]; exact (a Q _ _ _).symm)

end CatLib.ProjectiveNakayama
