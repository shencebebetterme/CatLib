/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:33:58 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.BasicFiber
public import CatLib.CategoryTheory.Abelian.FiniteLeftAdjoint

/-! # Exact vector-space functors are determined by simple ranks (EGNO 1.9.15)

Corepresentability turns exact functors into projective objects. Whenever
one projective has a simple quotient, the other must have the same quotient
if the dimensions agree. Split off its projective cover on both sides.
This cancellation argument works over arbitrary fields, even when simple
endomorphism algebras have dimension greater than one.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts

universe u v w
variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
    [FiniteAbelianCategory k C]

private theorem dim_pos_of_epi_simple {P S : C} [Simple S] (p : P ⟶ S) [Epi p] :
    0 < Module.finrank k (P ⟶ S) := by
  have : Nontrivial (P ⟶ S) := ⟨p, 0, fun h => Simple.not_isZero S (IsZero.of_epi_eq_zero p h)⟩
  exact Module.finrank_pos

/-- Remove one projective cover as a direct summand, retaining a projective
complement. -/
private theorem splitOffCover (A : SimpleProjectiveCovers C) (i : SimpleClass C)
    (P : C) [Projective P] (h : 0 < Module.finrank k (P ⟶ i.rep)) :
    ∃ K : C, Projective K ∧ Nonempty (P ≅ K ⊞ A.obj i) := by
  have := (Module.finrank_pos_iff_of_free k (P ⟶ i.rep)).mp h
  obtain ⟨p, hp⟩ := exists_ne (0 : P ⟶ i.rep)
  obtain ⟨f, hf, _⟩ := (A.isCover i).factors p inferInstance (epi_of_nonzero_to_simple hp)
  have hs := ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact f)
    (inferInstanceAs (Mono (kernel.ι f))) hf
  have : Projective (ShortComplex.kernelSequence f).X₃ := A.projective i
  let s := hs.splittingOfProjective
  let r : Retract (kernel f) P := ⟨kernel.ι f, s.r, s.f_r⟩
  exact ⟨kernel f, r.projective, ⟨s.isoBinaryBiproduct⟩⟩

private theorem dim_add_of_biprod {P K A : C} (e : P ≅ K ⊞ A) (S : C) :
    Module.finrank k (P ⟶ S) = Module.finrank k (K ⟶ S) + Module.finrank k (A ⟶ S) := by
  let b : (K ⊞ A ⟶ S) ≃ₗ[k] (K ⟶ S) × (A ⟶ S) :=
    { toFun f := (biprod.inl ≫ f, biprod.inr ≫ f)
      invFun x := biprod.desc x.1 x.2
      left_inv f := by apply biprod.hom_ext' <;> simp
      right_inv x := by simp
      map_add' f g := by simp
      map_smul' r f := by simp }
  exact ((Linear.homCongr k e (Iso.refl S)).trans b).finrank_eq.trans (Module.finrank_prod ..)

/-- Two projectives in a finite abelian category are isomorphic if their
spaces of maps to simple objects have the same dimensions. -/
theorem projective_iso_of_finrank_hom_simple (P Q : C) [pP : Projective P] [pQ : Projective Q]
    (h : ∀ i : SimpleClass C, Module.finrank k (P ⟶ i.rep) = Module.finrank k (Q ⟶ i.rep)) :
    Nonempty (P ≅ Q) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let d (X : C) := ∑ i : SimpleClass C, Module.finrank k (X ⟶ i.rep)
  induction P using (measure d).wf.induction generalizing Q pP with
  | h P ih =>
    by_cases z : IsZero P
    · have z' : IsZero Q := by
        by_contra hn
        obtain ⟨i, q, hq⟩ := (LocallyFinite.finite_length (k := k) Q).exists_epi_simple hn
        have : Subsingleton (P ⟶ i.rep) := ⟨fun a b => z.eq_of_src a b⟩
        have hd := dim_pos_of_epi_simple k q
        rw [← h i, Module.finrank_eq_zero_of_subsingleton] at hd
        exact lt_irrefl _ hd
      exact ⟨z.iso z'⟩
    obtain ⟨i, p, hp⟩ := (LocallyFinite.finite_length (k := k) P).exists_epi_simple z
    let A := SimpleProjectiveCovers.choose k C
    have pos := dim_pos_of_epi_simple k p
    obtain ⟨K, hk, ⟨e⟩⟩ := splitOffCover k A i P pos
    obtain ⟨L, hl, ⟨f⟩⟩ := splitOffCover k A i Q ((h i) ▸ pos)
    have less : d K < d P := by
      refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
      · rw [dim_add_of_biprod k e]
        exact Nat.le_add_right _ _
      · rw [dim_add_of_biprod k e]
        have := (A.isCover i).epi
        exact Nat.lt_add_of_pos_right (dim_pos_of_epi_simple k (A.π i))
    have eq (j : SimpleClass C) :
        Module.finrank k (K ⟶ j.rep) = Module.finrank k (L ⟶ j.rep) := by
      have hj := h j
      rw [dim_add_of_biprod k e, dim_add_of_biprod k f] at hj
      exact Nat.add_right_cancel hj
    obtain ⟨g⟩ := ih K less L eq
    exact ⟨e ≪≫ biprod.mapIso g (Iso.refl _) ≪≫ f.symm⟩

namespace FiniteAbelianCategory

/-- A representing object for an exact vector-space functor is projective.
An epimorphism lifts vectors, and naturality transfers the lift to morphisms. -/
theorem vectorFunctor_represented_by_projective (F : C ⥤ ModuleCat.{w} k)
    [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [∀ X, FiniteDimensional k (F.obj X)] :
    ∃ P : C, Projective P ∧ ∃ E : ∀ X, (P ⟶ X) ≃ₗ[k] F.obj X,
      ∀ {X Y : C} (a : P ⟶ X) (f : X ⟶ Y), E Y (a ≫ f) = (F.map f).hom (E X a) := by
  obtain ⟨P, E, hE⟩ := FiniteLeftAdjoint.vectorFunctor_represented k F
  refine ⟨P, ?_, E, hE⟩
  constructor
  intro X Y a f hf
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective (F.map f)).mp inferInstance (E Y a)
  refine ⟨(E X).symm x, (E Y).injective ?_⟩
  rw [hE, LinearEquiv.apply_symm_apply]
  exact hx

/-- Two exact linear functors to finite-dimensional vector spaces with the same
dimensions on simple objects are naturally isomorphic. This requires neither
faithfulness nor splitness. -/
theorem nonempty_iso_of_finrank_simple (F G : C ⥤ ModuleCat.{w} k)
    [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [∀ X, FiniteDimensional k (F.obj X)]
    [G.Additive] [G.Linear k] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [∀ X, FiniteDimensional k (G.obj X)]
    (h : ∀ (S : C) [Simple S], Module.finrank k (F.obj S) = Module.finrank k (G.obj S)) :
    Nonempty (F ≅ G) := by
  obtain ⟨P, hp, E, hE⟩ := vectorFunctor_represented_by_projective k F
  obtain ⟨Q, hq, D, hD⟩ := vectorFunctor_represented_by_projective k G
  obtain ⟨e⟩ := projective_iso_of_finrank_hom_simple k P Q (fun i =>
    (E i.rep).finrank_eq.trans ((h i.rep).trans (D i.rep).finrank_eq.symm))
  let t (X : C) := (E X).symm.trans ((Linear.homCongr k e (Iso.refl X)).trans (D X))
  refine ⟨NatIso.ofComponents (fun X => (t X).toModuleIso) ?_⟩
  intro X Y f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨a, rfl⟩ := (E X).surjective x
  change t Y ((F.map f).hom (E X a)) = (G.map f).hom (t X (E X a))
  rw [← hE]
  simp only [t, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, Linear.homCongr_apply,
    Iso.refl_hom, Category.comp_id, ← hD, Category.assoc]

end FiniteAbelianCategory
end CatLib
