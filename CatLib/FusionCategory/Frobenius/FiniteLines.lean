/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 01:45:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiniteSemisimple

/-! # Splitting from a finite family of invariant lines -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Boundary
open Representation Module
open scoped MonoidAlgebra
set_option backward.isDefEq.respectTransparency false

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V)

/-- A finite family of subspaces preserved by the positive generators gives a
finite quotient. Its kernel preserves each subspace individually. -/
theorem finite_permutation (S : Set G) (gen : Subgroup.closure S = ⊤)
    (L : Set (Submodule ℂ V)) (fin : L.Finite)
    (pos : ∀ g ∈ S, ∀ P ∈ L, P.map (ρ g) ∈ L) :
    ∃ q : G →* Equiv.Perm L, ∀ g ∈ q.ker, ∀ P ∈ L, P.map (ρ g) = P := by
  let := fin.to_subtype
  have mul (g h : G) (P : Submodule ℂ V) :
      P.map (ρ (g * h)) = (P.map (ρ h)).map (ρ g) := by
    rw [← Submodule.map_comp,map_mul]; rfl
  have one (P : Submodule ℂ V) : P.map (ρ 1) = P := by
    rw [map_one]; exact Submodule.map_id _
  have bij (g : G) (f : L → L) (hf : ∀ P, (f P).val = P.val.map (ρ g)) :
      Function.Bijective f := by
    suffices hi : Function.Injective f from ⟨hi,Finite.surjective_of_injective hi⟩
    intro P Q h
    have e := congrArg (fun x : L => x.val.map (ρ g⁻¹)) h
    simp only [hf,← mul,inv_mul_cancel,one] at e
    exact Subtype.ext e
  have stable (g : G) : ∀ P ∈ L, P.map (ρ g) ∈ L := by
    have h : g ∈ Subgroup.closure S := by rw [gen]; trivial
    induction h using Subgroup.closure_induction with
    | mem g h => exact pos g h
    | one => simp only [one,imp_self,implies_true]
    | mul g h _ _ a b => intro P hP; rw [mul]; exact a _ (b _ hP)
    | inv g _ ih =>
      intro P hP
      let f (p : L) : L := ⟨_,ih p.val p.property⟩
      obtain ⟨Q,hQ⟩ := (bij g f (fun _ => rfl)).2 ⟨P,hP⟩
      have he : Q.val.map (ρ g) = P := congrArg Subtype.val hQ
      rw [← he,← mul,inv_mul_cancel,one]
      exact Q.property
  let p (g : G) := Equiv.ofBijective (fun P : L => (⟨_,stable g P.val P.property⟩ : L))
    (bij g _ (fun _ => rfl))
  let q : G →* Equiv.Perm L := {
    toFun := p
    map_one' := by ext P : 1; exact Subtype.ext (one P.val)
    map_mul' g h := by ext P : 1; exact Subtype.ext (mul g h P.val) }
  exact ⟨q,fun g hg P hP => congrArg (fun e : Equiv.Perm L => (e ⟨P,hP⟩).val)
    (MonoidHom.mem_ker.mp hg)⟩

/-- A representation spanned by simultaneous eigenvectors splits. -/
theorem eigen_span (span : ∀ W : Submodule ℂ V,
    (∀ v, (∀ g, ∃ c : ℂ, c • v = ρ g v) → v ∈ W) → W = ⊤) :
    ρ.IsSemisimpleRepresentation := by
  let A := sSup {P : Submodule ℂ[G] ρ.asModule | IsSimpleModule ℂ[G] P}
  let W := (Subrepresentation.ofSubmodule' A).toSubmodule
  have top : W = ⊤ := by
    apply span
    intro v hv
    by_cases h : v = 0
    · rw [h]; exact W.zero_mem
    let U : Subrepresentation ρ := {
      toSubmodule := Submodule.span ℂ {v}
      apply_mem_toSubmodule := by
        intro g x hx
        obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton.mpr (hv g)) }
    have atom : IsAtom U.toSubmodule := Submodule.isAtom_iff_finrank_eq_one.mpr
      (finrank_span_singleton h)
    have simple : IsAtom U := by
      constructor
      · exact fun e => atom.1 (congrArg Subrepresentation.toSubmodule e)
      intro P hp
      exact SetLike.ext fun x => SetLike.ext_iff.mp
        (atom.2 _ (show P.toSubmodule < U.toSubmodule from
          ⟨hp.le,fun h => hp.not_ge h⟩)) x
    let E : Subrepresentation ρ ≃o Submodule ℂ[G] ρ.asModule :=
      Subrepresentation.subrepresentationSubmoduleOrderIso
    have le : E U ≤ A := le_sSup (isSimpleModule_iff_isAtom.mpr ((E.isAtom_iff U).mpr simple))
    exact le (show v ∈ U.toSubmodule from Submodule.mem_span_singleton_self v)
  apply (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mpr
  apply IsSemisimpleModule.of_sSup_simples_eq_top
  apply top_unique
  intro x _
  change ρ.asModuleEquiv x ∈ W
  rw [top]; trivial

end CatLib.Frobenius.Boundary
