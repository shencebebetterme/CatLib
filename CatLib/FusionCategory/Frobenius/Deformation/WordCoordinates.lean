/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:54:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.RegularSummands

/-! # Word bases for regular representations

Left multiplication in a basis of words containing the identity fixes
the columns at the identity and gives polynomial expansion coefficients.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module Hodge.Weighted Growth.Torus
variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {π : Representation ℂ G W}
variable {D : Type} [Fintype D] {b : D → G} {o : D}
    {A : Representation ℂ G (D → ℂ)}

def changeBasis (ρ : Representation ℂ G V) (e : V ≃ₗ[ℂ] W) : Representation ℂ G W :=
  (LinearEquiv.conjAlgEquiv ℂ e).toMonoidHom.comp ρ

theorem change_act (e : V ≃ₗ[ℂ] W) (g : G) (x : W) :
    changeBasis ρ e g x = e (ρ g (e.symm x)) := rfl

theorem change_summand (ρ : Representation ℂ G V) (e : V ≃ₗ[ℂ] W) :
    Summand ρ (changeBasis ρ e) ∧ Summand (changeBasis ρ e) ρ := by
  have i (g : G) (v : V) : e (ρ g v) = changeBasis ρ e g (e v) := by
    rw [change_act,LinearEquiv.symm_apply_apply]
  have p (g : G) (x : W) : e.symm (changeBasis ρ e g x) = ρ g (e.symm x) := by
    rw [change_act,LinearEquiv.symm_apply_apply]
  exact ⟨⟨e,e.symm,e.symm_apply_apply,i,p⟩,⟨e.symm,e,e.apply_symm_apply,p,i⟩⟩

structure Framed (b : D → G) (o : D) (A : Representation ℂ G (D → ℂ)) : Prop where
  unit : b o = 1
  action : ∀ i, A (b i) (Pi.basisFun ℂ D o) = Pi.basisFun ℂ D i
  span : Submodule.span ℂ (range (A ∘ b)) = Submodule.span ℂ (range A)

theorem Framed.independent (h : Framed b o A) : LinearIndependent ℂ (A ∘ b) := by
  apply LinearIndependent.of_comp (LinearMap.applyₗ (Pi.basisFun ℂ D o))
  have e : (LinearMap.applyₗ (Pi.basisFun ℂ D o) : End ℂ (D → ℂ) →ₗ[ℂ] _) ∘
      (A ∘ b) = Pi.basisFun ℂ D := funext h.action
  rw [e]
  exact (Pi.basisFun ℂ D).linearIndependent

theorem Framed.expansion (h : Framed b o A) (g : G) :
    A g = ∑ i, A g (Pi.basisFun ℂ D o) i • A (b i) := by
  let F : (D → ℂ) →ₗ[ℂ] End ℂ (D → ℂ) := (Pi.basisFun ℂ D).constr ℂ (A ∘ b)
  have l : Submodule.span ℂ (range A) ≤
      LinearMap.eqLocus LinearMap.id (F.comp (LinearMap.applyₗ (Pi.basisFun ℂ D o))) := by
    rw [← h.span]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change A (b i) = F (A (b i) (Pi.basisFun ℂ D o))
    rw [h.action]
    exact ((Pi.basisFun ℂ D).constr_basis ℂ (A ∘ b) i).symm
  have a : A g = F (A g (Pi.basisFun ℂ D o)) := l (Submodule.subset_span (mem_range_self g))
  apply a.trans
  unfold F
  rw [Basis.constr_apply_fintype]
  exact Finset.sum_congr rfl (fun _ _ => rfl)

theorem word_basis [FiniteDimensional ℂ V] [Nontrivial V] (ρ : Representation ℂ G V) :
    ∃ (D : Type) (_ : Fintype D) (b : D → G) (o : D) (L : Basis D ℂ (Image ρ)),
      b o = 1 ∧ ∀ i, L i = word ρ (b i) := by
  have l : LinearIndepOn ℂ (word ρ) {1} :=
    (linearIndepOn_singleton_iff ℂ).mpr (by rw [map_one]; exact one_ne_zero)
  let s := l.extend (subset_univ _)
  have t := (l.linearIndepOn_extend (subset_univ _)).linearIndependent
  have d : Submodule.span ℂ (range (fun i : s => word ρ i.val)) = ⊤ := by
    rw [← image_eq_range,l.span_image_extend_eq_span_image,image_univ,word_span]
  let := t.finite
  exact ⟨s,Fintype.ofFinite _,Subtype.val,⟨1,l.subset_extend (subset_univ _) rfl⟩,
    Basis.mk t d.ge,rfl,fun _ => Basis.mk_apply _ _ _⟩


theorem regular_framed {L : Basis D ℂ (Image ρ)} (u : b o = 1)
    (e : ∀ i, L i = word ρ (b i)) : Framed b o (changeBasis (regular ρ) L.equivFun) := by
  have j (i) : L.equivFun (word ρ (b i)) = Pi.basisFun ℂ D i := by
    rw [← e,Pi.basisFun_apply]
    funext k
    rw [Basis.equivFun_self,Pi.single_apply]
    split_ifs <;> first | rfl | grind
  refine ⟨u,?_,?_⟩
  · intro i
    rw [change_act,← j o,LinearEquiv.symm_apply_apply,u,map_one]
    change L.equivFun (word ρ (b i) * 1) = _
    rw [mul_one,j]
  let F := (LinearEquiv.conjAlgEquiv ℂ L.equivFun).toLinearMap.comp (Algebra.lmul ℂ (Image ρ)).toLinearMap
  have a : Submodule.span ℂ (range (word ρ ∘ b)) = Submodule.span ℂ (range (word ρ)) := by
    rw [word_span,show word ρ ∘ b = L from (funext e).symm,L.span_eq]
  have d := congrArg (Submodule.map F) a
  rw [Submodule.map_span,Submodule.map_span,← range_comp,← range_comp] at d
  exact d

theorem framed_summand [FiniteDimensional ℂ V] [Nontrivial V]
    (s : ρ.IsSemisimpleRepresentation) :
    ∃ (D : Type) (_ : Fintype D) (b : D → G) (o : D) (A : Representation ℂ G (D → ℂ)),
      A.IsSemisimpleRepresentation ∧ Framed b o A ∧
        Summand ρ (copies A (Fin (finrank ℂ V))) := by
  obtain ⟨X,_,a,i,L,u,e⟩ := word_basis ρ
  obtain ⟨h,k⟩ := change_summand (regular ρ) L.equivFun
  exact ⟨X,inferInstance,a,i,_,k.semi (regular_ss s),regular_framed u e,
    (regular_summand s).trans (copies_summand h _)⟩
end CatLib.Frobenius.Deformation
