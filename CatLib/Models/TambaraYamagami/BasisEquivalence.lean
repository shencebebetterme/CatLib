/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:42:26 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.NormalBasis
public import CatLib.Models.TambaraYamagami.Relabel
public import CatLib.FusionCategory.FSymbol.Reindex
public import CatLib.FusionCategory.FSymbol.Transport

/-! # Label changes of standard Tambara–Yamagami bases

Extract the isometry realized by a given tensor equivalence. Keeping the
map on labels allows the same comparison to test braidings and twists. -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.NormalBasis
open CategoryTheory TensorCategory FSymbol
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {A B : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [AddCommGroup B] [Fintype B] [DecidableEq B]
    {C D : Type*} [CategoryTheory.Category C] [FusionCategory ℂ C]
    [CategoryTheory.Category D] [FusionCategory ℂ D]
    (P : NormalBasis A C) (Q : NormalBasis B D)

omit [Fintype A] [Fintype B] in
theorem compatible (f : A ≃+ B) (a b c : Label A) :
    allowed a b c ↔ allowed (labelEquiv f a) (labelEquiv f b) (labelEquiv f c) := by
  rw [allowed,allowed,labelEquiv_fusion]

/-- The reordered trivalent vertices. -/
abbrev reindex (f : A ≃+ B) := Q.basis.reindex (labelEquiv f) (compatible f)

theorem reindex_unital (f : A ≃+ B) : ∃ ε, (Q.reindex f).IsUnital (.grp 0) ε :=
  Q.basis.reindex_unital (labelEquiv f) (compatible f) Q.unital (by simp)

theorem reindex_generates (f : A ≃+ B) : (Q.reindex f).Generates :=
  Q.basis.reindex_generates (labelEquiv f) (compatible f) Q.generates

theorem reindex_associator (f : A ≃+ B) :
    (Q.reindex f).fSymbol = fSymbol (reindexedPairing Q.χ f) Q.τ := by
  let i : ParameterIso (reindexedPairing Q.χ f) Q.τ Q.χ Q.τ :=
    ⟨f,fun _ _ => rfl,rfl⟩
  funext a b c d x y
  let r := labelEquiv f
  change Q.basis.fSymbol (r a) (r b) (r c) (r d) (r x) (r y) = _
  rw [Q.associator]
  exact i.map_fSymbol a b c d x y

theorem same_associator (i : ParameterIso P.χ P.τ Q.χ Q.τ) :
    P.basis.fSymbol = (Q.reindex i.equiv).fSymbol := by
  rw [P.associator,Q.reindex_associator]
  have h : reindexedPairing Q.χ i.equiv = P.χ := funext fun a => funext (i.map_pairing a)
  exact congrArg₂ fSymbol h.symm i.map_scalar.symm

/-- The tensor equivalence sends every label according to a single
isometry, which preserves the scalar as well as the bicharacter. -/
theorem map_labels (E : C ≌ D) [E.functor.Additive] [E.functor.Linear ℂ] [E.functor.Monoidal] :
    ∃ i : ParameterIso P.χ P.τ Q.χ Q.τ,
      ∀ a, Nonempty (E.functor.obj (P.basis.X a) ≅ Q.basis.X (labelEquiv i.equiv a)) := by
  obtain ⟨r,obj,fus⟩ := P.basis.label_change Q.basis P.generates Q.generates E
  simp only [P.multiplicity,Q.multiplicity] at fus
  obtain ⟨f,rfl,_⟩ := existsUnique_labelEquiv r fus
  obtain ⟨g,hg⟩ := P.basis.exists_gauge (Q.reindex f) E.functor (fun a => (obj a).some)
  rw [P.associator,Q.reindex_associator,gauge_eq_recoupling] at hg
  obtain ⟨h,t⟩ := parameters_eq_of_gauge hg.symm
  exact ⟨⟨f,fun a b => congrFun (congrFun h a) b,t⟩,obj⟩

/-- Every prescribed isometry is realized by a linear tensor equivalence
with the indicated action on the original simple objects. -/
theorem tensor_of_iso (i : ParameterIso P.χ P.τ Q.χ Q.τ) :
    ∃ E : C ≌ D, E.functor.Linear ℂ ∧ Nonempty E.functor.Monoidal ∧
      ∀ a, Nonempty (E.functor.obj (P.basis.X a) ≅ Q.basis.X (labelEquiv i.equiv a)) := by
  obtain ⟨_,u⟩ := Q.reindex_unital i.equiv
  exact P.basis.tensor_equivalence (Q.reindex i.equiv) (P.same_associator Q i)
    P.unital u P.generates (Q.reindex_generates i.equiv)

theorem tensor_iff :
    IsTensorEquivalent ℂ C D ↔ Nonempty (ParameterIso P.χ P.τ Q.χ Q.τ) := by
  rw [isTensorEquivalent_iff]
  constructor
  · rintro ⟨E,m,ad,lin⟩
    exact ⟨(P.map_labels Q E).choose⟩
  · rintro ⟨i⟩
    obtain ⟨E,l,⟨m⟩,_⟩ := P.tensor_of_iso Q i
    exact ⟨E,m,Functor.additive_of_preserves_binary_products E.functor,l⟩

end CatLib.TambaraYamagami.NormalBasis
